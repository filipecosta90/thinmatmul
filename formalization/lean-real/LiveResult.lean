import Adaptive
import LiveCompare
import LiveKept
import RouteChoice

/-! The remaining comparison can use the smaller row space. The
zero coefficients outside it follow from the crop in the reader. -/
namespace ThinMatmul.LiveChart
open PackedBranch PackedBranch.Parallel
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

open VectorBranch.Routed (Ready)
open LiveCap (Marked)
open Adaptive (cfg)

def Matches (hI : 0 < I) (o : Cut.Order u F)
    (g : Flow (K hm) s (returned jobs (n^50) V) q u.kept) : Prop :=
  ∃ (f : Layout u I F) (a : Cut.Script f (jobs.map Job.batch)) (e : Addresses u I F G),
    Recognized o f a e ∧ ∀ j (w : Selected 0 j) (y : End u I G),
      g.Simulates I w.val y.val (onRow I u.kept F) (physical o f a hm hI j (e j ⟨w,y⟩))

theorem realizes_of_coincides (o : Cut.Order u F)
    (g : Flow (K hm) s (returned jobs (n^50) V) q u.kept)
    (ready : Ready n g) (coincides : ∀ I (hI : 0 < I), Matches hI o g) :
    Realizes n d (Flow.Crop.mk u.kept u.fits g) := by
  refine ⟨ready,?_⟩
  intro I hI
  obtain ⟨f,a,e,recog,sim⟩ := coincides I hI
  refine ⟨_,_,trimX (K hm) I F u.fits,_,model_of_simulation o f a e hI g recog sim,?_,?_⟩
  · exact fun w y z => (g.widen_at u.fits I w y z).symm
  · exact g.widen_off u.fits I

end
end ThinMatmul.LiveChart
