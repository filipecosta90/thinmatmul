import Adaptive
import LivePrepend
import LiveStop

/-! Induction over the exact list of windows in a marked block. The
layout and the timing are independent of the held history. -/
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
theorem replace (R : Row hm W G f B j ps c b) (hI : 0 < I)
    {a b : Actions f} (eq : ∀ p ∈ ps, a p = b p) {put} (h : R.Done hI a put) :
    R.Done hI b put := by
  intro w y
  obtain ⟨h',v,e,sim⟩ := h w y
  refine ⟨h',v,e,?_⟩
  have aux : output m hI ps a = output m hI ps b := by
    unfold output
    have g := List.map_congr_left (l:=ps.reverse)
      (f:=fun p => ((a p).run m hI).reset)
      (g:=fun p => ((b p).run m hI).reset)
      (fun r hr => by rw [eq r (List.mem_reverse.mp hr)])
    rw [g]
  rw [← aux]
  exact sim

theorem execute_all (R : Row hm W G f B j ps c b) (hI : 0 < I)
    (sched : Schedule (First I u.kept F)) (cross : Crossing)
    (ht : Heights lo b ps) (ord : ps.Pairwise Before)
    (mem : ∀ p ∈ ps, p ∈ o.seq) (bounds : Within ps (strip ps).length) :
    ∃ (a : Actions f), ∃ put, (∀ p, (a p).code = B.issued j p) ∧ R.Done hI a put := by
  induction ps generalizing c b with
  | nil =>
    obtain ⟨put,h⟩ := finish_all R hI
    exact ⟨_,put,fun _ => rfl,h⟩
  | cons p ps ih =>
    have pos := position ord bounds rfl
    obtain ⟨D⟩ := R.step ht.1 cross
    obtain ⟨g⟩ := p.2.assign (R.boundary ht.1 pos)
    have sub : Within ps (strip ps).length := by rw [pos]; exact earlier_than ord
    obtain ⟨a,put,code,done⟩ := ih (next D ord pos) ht.2 (List.pairwise_cons.mp ord).2
      (fun _ h => mem _ (List.mem_cons_of_mem _ h)) sub
    let b := Function.update a p (R.pass g)
    have hit : b p = R.pass g := Function.update_self ..
    have old (r : Piece u F) (ne : r ≠ p) : b r = a r := Function.update_of_ne ne _ _
    refine ⟨b,put,?_,R.prepend g D hI sched (mem _ List.mem_cons_self) ord b hit put ?_⟩
    · intro r
      by_cases e : r = p
      · subst r; rw [hit]; rfl
      rw [old r e,code]
    · refine replace (next D ord pos) hI ?_ done
      intro r hr
      exact (old r (by
        rintro rfl
        exact Nat.lt_irrefl _ ((List.pairwise_cons.mp ord).1 r hr).2)).symm

end Row
end Front
end
end ThinMatmul.LiveChart
