import Adaptive
import LiveAdvance

/-! Each nonzero value of a residual flow occurs at the address of
a real row. Hence the prescribed history suffices for the compiled
window even though its action is defined on the entire rectangle. -/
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

open BlockVariance.Reader (Cursor)
theorem occurs {l : List (BlockVariance.Reader (E m) n)} {a} (i : Cursor a l) : a ∈ l := by
  induction i with
  | here => exact List.mem_cons_self
  | later _ _ ih => exact List.mem_cons_of_mem _ ih

theorem uniform (p : Piece u F) (a : p.2.Pass f) (m : ℕ) (hI : 0 < I) :
    Uniform (a.run m hI) (stamps n p.1).length := by
  intro x b i
  have h := occurs i
  change b ∈ DyadicBlock.Dual.make (E m) (level n) p.1.reverse _ _
    (Residues.shapes p.2.ps x.2) at h
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
  change (DyadicBlock.Dual.perRoot (level n) p.1.reverse).length = _
  rw [← List.length_map (f:=glyph),ordered_digits u,Cut.D,DyadicBlock.Dual.chronological]

theorem occupied {ps : List (Piece u F)} {N : Front hm z W G ps c b}
    (A : N.Rows I ↪ First I u.kept F) {v : History (N.jobs.map Job.batch)}
    {y : First I W G} {r : First I u.kept F → E m}
    (sim : N.flow.Simulates I v y.val (address A) (scalar hm r))
    {i} (nz : r i ≠ 0) : ∃ a, A a = i := by
  by_contra no
  apply nz
  apply (extension hm).inj
  rw [(extension hm).h.zero]
  apply sim.outside y.property
  intro x hx
  rw [address_val A ⟨x,hx⟩]
  exact fun he => no ⟨_,Option.some.inj he⟩

variable (D : R.BatchStep ht)
theorem aligned (hp : p ∈ o.seq) (ord : (p::ps).Pairwise Before)
    (w : Selected 0 j) (hI : 0 < I) (v : History ((D.turn (R.child w)).next.jobs.map Job.batch))
    (y : First I W G) (r : First I u.kept F → E m)
    (sim : (D.turn (R.child w)).next.flow.Simulates I v y.val
      (address (moved D (R.child w)).put) (scalar hm r)) :
    Aligned ((R.pass g).run m hI) ((R.node (R.key w)).ticket (R.head w)).got r := by
  intro x b nz
  let T := D.turn (R.child w)
  let e := D.expose (R.child w)
  obtain ⟨a,eqa⟩ := occupied (N:=T.next) (moved D (R.child w)).put sim nz
  rw [← Live.at_put,← eqa]
  let d := outlet T e I a
  let s := R.outside g (R.key w)
  have put : (moved D (R.child w)).put a = (R.pass g).axis.chart.run (s d.1,d.2) :=
    (g.entry ⟨R.key w,d.1⟩ d.2).symm
  rw [put,Pass.run, Cut.read]
  have hit := (R.pass g).axis.label (s d.1) d.2
  rw [hit,Equiv.symm_apply_apply,Cut.check,Function.comp_apply]
  have cod := R.code g hp ord w d.1
  change (R.pass g).code (p.2.past (s d.1).1) = _ at cod
  rw [cod]
  exact ((R.node (R.key w)).ticket (R.head w)).read_closeWindow I m
    (R.node (R.key w)).row T.out T.path.sweep e
    ((R.node (R.key w)).fresh (List.cons_ne_nil _ _)) T.next.size a

end Row
end Front
end
end ThinMatmul.LiveChart
