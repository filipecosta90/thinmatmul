import Adaptive
import LiveRow

/-! Advance all the distinct prefix addresses by one ticket. The
choices still occupy disjoint rows because each output records the
actual exchanges, including on a short last window. -/
namespace ThinMatmul.LiveChart
open PackedBranch
open IntegralAlgebra
open VectorBranch (On Selected)
open ChainRows.Prefix.Machine
open ReaderPolicy WindowPower
open LiveCap (Site)
open PackedHistory (History)
open MultiTensor (delta)
open scoped Classical
noncomputable section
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

namespace Row
variable (R : Row hm W G f B j (p::ps) c b)
    {ht : b = p.2.base+p.1.length} {pos : (strip ps).length = p.2.start}
    (g : p.2.Assignment (R.boundary ht pos))

abbrev Children := R.A × Set.range R.head

def child (w : Selected 0 j) : R.Children := (R.key w,⟨R.head w,w,rfl⟩)

theorem fixed_both (x y : Set.range R.head) : Fixed 0 x.val y.val := by
  obtain ⟨_,v,rfl⟩ := x
  obtain ⟨_,w,rfl⟩ := y
  exact (fixed_cut (l:=(cfg n z).batches (ticks p) c)
    (r:=batches (cfg n z) ps (finish (cfg n z) c (ticks p))) _ _ (R.same v w)).1

theorem same_code (a : R.A) (x y : Set.range R.head) :
    ((R.node a).ticket x.val).code = ((R.node a).ticket y.val).code := by
  simp only [ticket,Ticket.code,held_columns _ _ (R.fixed_both x y)]

structure BatchStep (ht : b = p.2.base+p.1.length) where
  turn : ∀ a : R.Children, (R.node a.1).Turn a.2.val
  expose : ∀ a, Exits (turn a)
  pass : ∀ a (hI : 0 < I) (k : p.2.Pass f) (o' : (R.node a.1).Outside I ↪ p.2.Other I),
    Passes ht (turn a) (expose a) (R.atRow a.1) hI k o'

theorem step (ht : b = p.2.base+p.1.length) (cross : Crossing) :
    Nonempty (R.BatchStep ht) := by
  let t := fun a : R.Children => (Front.turn (R.node a.1) a.2.val ht).some
  exact ⟨t,fun a => (cross ht (t a)).choose,
    fun a hI k o' => (cross ht (t a)).choose_spec (R.atRow a.1) hI k o'⟩

variable {R} (D : R.BatchStep ht)

def moved (a : R.Children) : Position f (D.turn a).next :=
  advance ht (R.atRow a.1) (D.turn a) (D.expose a)

theorem separate_child (a b : R.Children) (x : (D.turn a).next.Rows I)
    (y : (D.turn b).next.Rows I) (eq : (moved D a).put x = (moved D b).put y) : a = b := by
  obtain ⟨a,r⟩ := a
  obtain ⟨b,t⟩ := b
  let X := outlet (D.turn (a,r)) (D.expose (a,r)) I x
  let Y := outlet (D.turn (b,t)) (D.expose (b,t)) I y
  have e := R.sep a b (((R.node a).inlet ht I).symm X)
    (((R.node b).inlet ht I).symm Y) eq
  subst b
  have h := (enter ht (R.atRow a)).injective
    (show enter ht (R.atRow a) X = enter ht (R.atRow a) Y from eq)
  have eqt := Ticket.of_close (R.same_code a r t)
    (h:=(D.turn (a,r)).path.sweep) (h':=(D.turn (a,t)).path.sweep)
    (e:=D.expose (a,r)) (e':=D.expose (a,t)) (m:=m) (m':=m) (a:=x) (b:=y)
    (f:=(R.node a).fresh (List.cons_ne_nil _ _))
    (f':=(R.node a).fresh (List.cons_ne_nil _ _))
    (g:=(D.turn (a,r)).next.size) (g':=(D.turn (a,t)).next.size) (Prod.mk.inj h).2
  exact Prod.ext rfl (Subtype.ext (eq_of_heq (Ticket.mk.inj eqt).2.2))

include D in
def next (ord : (p::ps).Pairwise Before) (pos : (strip ps).length = p.2.start) :
    Row hm W G f B j ps (finish (cfg n z) c (ticks p)) p.2.base where
  A := R.Children
  node a := (D.turn a).next
  atRow := moved D
  sep := separate_child D
  key := R.child
  data := R.tail
  same v w := (fixed_cut (l:=(cfg n z).batches (ticks p) c)
    (r:=batches (cfg n z) ps (finish (cfg n z) c (ticks p))) _ _ (R.same v w)).2
  tickets w r hr := by
    have ne : p ≠ r := by
      rintro rfl
      exact Nat.lt_irrefl _ ((List.pairwise_cons.mp ord).1 p hr).2
    rw [R.tickets _ _ (List.mem_cons_of_mem _ hr),LiveChart.rest _ _ _ _ _ ne,
      (D.turn (R.child w)).state]
    rfl
  prior w y r hr miss := by
    by_cases eq : r = p
    · subst r
      rw [R.active w]
      exact Position.accepted ht (R.atRow (R.key w)) pos (D.turn (R.child w))
        (D.expose (R.child w)) y
    exact R.prior w (((R.node (R.key w)).inlet ht I).symm
      (outlet (D.turn (R.child w)) (D.expose (R.child w)) I y))
      r hr (by simp [eq,miss])
end Row
end Front
end
end ThinMatmul.LiveChart
