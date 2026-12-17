import Adaptive
import LiveDone

/-! No more clocks remain at the empty suffix. The return injection
keeps the selected rows and reorders their numbered roots. -/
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
open ReaderPolicy.Shared (ranks)
theorem no_jobs (N : Front hm z W G ([] : List (Piece u F)) c b) :
    N.jobs.map Job.batch = [] := congrArg Sigma.fst N.policy

def standard (f : Layout u I F) (B : Book z o) (j : History (jobs.map Job.batch)) :
    Actions f := fun p => ⟨p.2.canonical f,rfl,B.issued j p⟩

def finalRank (l : List Batch) (e : l = []) : History l := Book.convert e ()

theorem finish_all (R : Row hm W G f B j [] c b) (hI : 0 < I) :
    ∃ put, R.Done hI (standard f B j) put := by
  have fin := fun w => terminal (X:=First I u.kept F) (R.node (R.key w)) I
  let put := fun w => (fin w).choose.trans (R.atRow (R.key w)).put
  refine ⟨put,?_⟩
  intro w y
  let N := R.node (R.key w)
  let h := finalRank _ (no_jobs N)
  refine ⟨fun p hp => R.prior w ((fin w).choose y) p hp (by simp),h,?_,?_⟩
  · exact ranks_convert (no_jobs N) ()
  have eq := (fin w).choose_spec y h (R.atRow (R.key w)).put
  have he : PackedBranch.Parallel.Physical.basis (K:=K hm) (some (put w y)) =
      scalar hm (output m hI [] (standard f B j) (put w y)) := by
    funext x
    simp only [Parallel.Physical.basis,scalar,Function.comp_apply,output,List.reverse_nil,
      List.map_nil,Reset.original,id_eq]
    by_cases e : put w y = x
    · subst x; simp [delta,(extension hm).h.one]
    simp [delta,e,(extension hm).h.zero]
  rw [← he]
  exact eq
end Row
end Front
end
end ThinMatmul.LiveChart
