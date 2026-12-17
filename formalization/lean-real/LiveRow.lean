import Adaptive
import LiveEarly

/-! Process every surviving history of one held row in parallel.
A prefix selects one residual flow. Different prefixes occupy disjoint
parts of the initial array. -/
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


structure Row (hm : 0 < m) (W : Dots) (G : Shapes s) (f : Layout u I F) (B : Book z o)
    (j : History (jobs.map Job.batch)) (ps : List (Piece u F)) (c : Counts) (b : ℕ) where
  A : Type
  node : A → Front hm z W G ps c b
  atRow : ∀ a, Position f (node a)
  sep : ∀ a b x y, (atRow a).put x = (atRow b).put y → a = b
  key : Selected 0 j → A
  data : Selected 0 j → records z ps c
  same : ∀ x y, Fixed 0 (data x) (data y)
  tickets : ∀ (w : Selected 0 j) (p : Piece u F), p ∈ ps →
    B.ticket p w = track z ps (node (key w)).state (data w) p
  prior : ∀ (w : Selected 0 j) y, Back B w (f.symm ((atRow (key w)).put y)).1 ps

namespace Row
variable (R : Row hm W G f B j (p::ps) c b)

abbrev passive := Σ a, (R.node a).Outside I

def insert (ht : b = p.2.base+p.1.length) :
    R.passive × p.2.Local ↪ First I u.kept F where
  toFun x := enter ht (R.atRow x.1.1) (x.1.2,x.2)
  inj' := by
    rintro ⟨⟨a,i⟩,x⟩ ⟨⟨b,k⟩,y⟩ eq
    have e := R.sep a b (((R.node a).inlet ht I).symm (i,x))
      (((R.node b).inlet ht I).symm (k,y)) eq
    subst b
    have h := (enter ht (R.atRow a)).injective (show enter ht (R.atRow a) (i,x) =
      enter ht (R.atRow a) (k,y) from eq)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl

def boundary (ht : b = p.2.base+p.1.length) (pos : (strip ps).length = p.2.start) :
    p.2.Boundary f R.passive where
  put := R.insert ht
  outside x := spectator ht (R.atRow x.1) x.2
  word x y := Position.spectator_word ht (R.atRow x.1) pos x.2 y

variable {ht : b = p.2.base+p.1.length} {pos : (strip ps).length = p.2.start}
    (g : p.2.Assignment (R.boundary ht pos))

def pass : p.2.Pass f := ⟨g.axis,g.order,B.issued j p⟩

def outside (a : R.A) : (R.node a).Outside I ↪ p.2.Other I :=
  ⟨fun x => g.addr ⟨a,x⟩,fun _ _ e => eq_of_heq (Sigma.mk.inj (g.addr.injective e)).2⟩

def head (w : Selected 0 j) := (separate p ps c z (R.data w)).1
def tail (w : Selected 0 j) := (separate p ps c z (R.data w)).2

theorem active (w : Selected 0 j) :
    B.ticket p w = (R.node (R.key w)).ticket (R.head w) :=
  (R.tickets w p List.mem_cons_self).trans (first ..)

theorem code (hp : p ∈ o.seq) (ord : (p::ps).Pairwise Before)
    (w : Selected 0 j) (i : (R.node (R.key w)).Outside I) :
    (R.pass g).issued (R.outside g (R.key w) i) =
      ((R.node (R.key w)).ticket (R.head w)).code := by
  let x := p.2.inhabited.some
  let a := ((R.node (R.key w)).inlet ht I).symm (i,x)
  let y := (f.symm ((R.atRow (R.key w)).put a)).1
  have h : B.Past p w y := by
    intro r hr e
    apply R.prior w a r hr
    intro hx
    rcases List.mem_cons.mp hx with rfl | hz
    · exact Nat.lt_irrefl _ e.2
    · exact (Nat.lt_asymm e.2 ((List.pairwise_cons.mp ord).1 r hz).2)
  have tag : (R.outside g (R.key w) i).1 = (p.2.join.symm y).1 :=
    g.label ⟨R.key w,i⟩
  change B.issued j p (p.2.past (R.outside g (R.key w) i).1) = _
  rw [tag,← R.active w]
  exact B.issued_at hp h

end Row
end Front
end
end ThinMatmul.LiveChart
