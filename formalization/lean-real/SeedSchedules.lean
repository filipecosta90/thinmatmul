import LiveLoop
import SeedCut
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5500
namespace ThinMatmul.LiveChart
open PackedBranch
open IntegralAlgebra
open VectorBranch (On Selected)
open ChainRows.Prefix.Machine
open ReaderPolicy WindowPower
open LiveCap (Site)
open PackedHistory (History)
open MultiTensor (delta)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d s I m : ℕ} {hm : 0 < m}
    {V : Dots} {jobs : List Job} {F G : Shapes s}
    {q : Plan s jobs F G} {u : Site n d s jobs V}

open Cut
open PackedHistory (Batch Rank Policy execute numbers empty)
open ThinMatmul.Dyadic (Pair level)
open RunClock (Counts State)
open ClockPlan (finish)
open Adaptive (cfg)
open ReaderPolicy.DyadicBlock (itinerary)
open BlockVariance (parts)
open Population (ell)
variable {z : Adaptive} {c : Counts} {a : RunClock.Config} {l : List Batch}
  {ps : List (Piece u F)} {p : Piece u F} {o : Cut.Order u F}
open LiveCap (Stamp steps)
open LiveCap.Inventory (Deck glyph stamps)
open BlockVariance (Tuple Move)
open ReaderResidue (Digits)
variable {es ts : List Stamp} {ls : List ℕ} {e : Stamp}

open PackedBranch.Parallel (Flow)
open LiveCap.Inventory (Board Mapped baseWidths)
variable {W : Dots} {b : ℕ}

open VectorBranch (Fixed fixed_cut)
open LiveCap.Inventory (Waiting Exposed)
open Front (Position Exits)
open Front.Position (enter advance entered spectator)
variable {f : Layout u I F} {B : Book z o} {j : History (jobs.map Job.batch)}
  {lo : ℕ}

namespace Front
variable {A : Type}

def pickFixed : {l : List Batch} → (x y : History l) → Decidable (Fixed 0 x y)
  | [],_,_ => isTrue trivial
  | b :: l,x,y =>
    letI := pickFixed (l:=l) x.2 y.2
    inferInstanceAs (Decidable ((b.held = 0 → y.1 = x.1) ∧ Fixed 0 x.2 y.2))

def allFixed (x : History l) : Schedule (Selected 0 x) :=
  letI : DecidablePred (Fixed 0 x) := pickFixed x
  let xs := (PackedHistory.all l).filter fun y => decide (Fixed 0 x y)
  { entries := xs.attach.map (fun y => ⟨y.val,of_decide_eq_true (List.mem_filter (p:=fun z => decide (Fixed 0 x z)) |>.mp y.property).2⟩)
    covers y := by
      have h : y.val ∈ xs := List.mem_filter.mpr ⟨PackedHistory.mem_all _,decide_eq_true y.property⟩
      exact List.mem_map.mpr ⟨⟨y.val,h⟩,List.mem_attach _ _,rfl⟩ }

def enum {X : Type} (l : List X) : Schedule (On l) := ⟨l.attach,List.mem_attach _⟩

def enumPair {A : Type} {T : A → Type} (sa : Schedule A) (t : ∀ z, Schedule (T z)) :
    Schedule (Σ z, T z) where
  entries := sa.entries.flatMap (fun z => (t z).entries.map (Sigma.mk z))
  covers y := List.mem_flatMap.mpr ⟨y.1,sa.covers _,List.mem_map.mpr ⟨y.2,(t y.1).covers _,rfl⟩⟩

def historyEq : (bs : List Batch) → DecidableEq (History bs)
  | [] => inferInstanceAs (DecidableEq Unit)
  | h::hs =>
    letI := historyEq hs
    inferInstanceAs (DecidableEq (Rank h × History hs))

/-- Keep each projected history once. Reenumerating an entire history for
each window would multiply the traversal by irrelevant future labels. -/
def valuesOf {A : Type} (sa : Schedule A) (f : A → History l) : Schedule (Set.range f) :=
  letI := historyEq l
  let v := sa.entries.map (fun a => (⟨f a,a,rfl⟩ : Set.range f))
  { entries := v.dedup
    covers := by
      rintro ⟨_,a,rfl⟩
      exact List.mem_dedup.mpr (List.mem_map.mpr ⟨a,sa.covers _,rfl⟩) }

theorem values_distinct {A : Type} (sa : Schedule A) (f : A → History l) :
    (valuesOf sa f).entries.Nodup := by
  let _ := historyEq l
  exact List.nodup_dedup _

theorem values_bound {A : Type} (sa : Schedule A) (f : A → History l) :
    (valuesOf sa f).size ≤ (PackedHistory.all l).length := by
  have nd := values_distinct sa f
  have bound := (nd.map Subtype.val_injective).length_le_of_subset
    (show (valuesOf sa f).entries.map Subtype.val ⊆ PackedHistory.all l from
      fun _ _ => PackedHistory.mem_all _)
  rwa [List.length_map] at bound

namespace Row
variable (R : Row hm W G f B j (p::ps) c b)
def kids (sa : Schedule R.A) : Schedule R.Children :=
  sa.pair (valuesOf (allFixed j) R.head)

theorem kids_size (sa : Schedule R.A) :
    (R.kids sa).size ≤ sa.size * (PackedHistory.all ((cfg n z).batches (ticks p) c)).length := by
  rw [kids,Schedule.size_pair]
  exact Nat.mul_le_mul_left _ (values_bound _ _)

theorem kids_distinct (sa : Schedule R.A) (nd : sa.entries.Nodup) :
    (R.kids sa).entries.Nodup := by
  have nd' := values_distinct (allFixed j) R.head
  exact nd.product nd'

theorem kids_amortized (sa : Schedule R.A) :
    (R.kids sa).size * (PackedHistory.all (batches (cfg n z) ps
        (ClockPlan.finish (cfg n z) c (ticks p)))).length ≤
      sa.size * (PackedHistory.all (batches (cfg n z) (p::ps) c)).length := by
  refine (Nat.mul_le_mul_right _ (R.kids_size sa)).trans ?_
  rw [Nat.mul_assoc,batches,PackedHistory.all_length,PackedHistory.all_length,
    PackedHistory.all_length,List.map_append,List.prod_append]

open LiveCap.Inventory (Numeral)
def users (N : Front hm z W G (p::ps) c b) (I : ℕ) : Numeral (N.Outside I) :=
  let part (i) := (N.row i).addrP.prod (Numeral.pending s n ((p::ps).length-1) (flat ps))
  (Numeral.fin I).prod ((part 2).prod ((part 1).prod (Numeral.deck s (stamps n p.1))))

def fans (N : Front hm z W G (p::ps) c b) (I : ℕ) :
    Schedule (N.Outside I) :=
  image (Schedule.fin (users N I).size) (users N I).code.symm

def passiveRows (sa : Schedule R.A) : Schedule R.passive :=
  enumPair sa (fun a => fans (R.node a) I)
end Row
end Front
end ThinMatmul.LiveChart
