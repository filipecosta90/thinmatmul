import GradeWindow

/-! Compute the eight scores for a window from the labels of its row.
The two parity classes share a single scan of the row coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open GradedMoments Layer WindowPower WindowShear RationalStop BlockVariance.Reader
variable {F : Type} [Lean.Grind.CommRing F] {n h : ℕ} {S : Type}

theorem atStage (hn : 2 ≤ n) {l : List (BlockVariance.Reader F n)} (w : Stage l)
    (z : Cells (h+1) (BlockVariance.Reader.roots l)) :
    ((Tape.ofChunk (w.compile (fieldBias : Bias ℚ) h hn)).inner.map (fun b => b.grade z)) =
      (bank h false (address h (factors (BlockVariance.Reader.roots l)) z)).map Fraction.read := by
  rw [drawn]
  simp only [profile,Stage.compile,chunk,widenProgram,Function.comp_def,
    varyBlocks,varyRound,List.map_cons,List.map_nil,
    draw,shift,List.cons_append,List.nil_append]
  simp only [widenBlock,varyShear,windowGrade,Wire.block,bank,round]
  simp [Layer.Block.raw,zero_value]

def labels (q : RationalStop.Frame F n h S) (s : S) :=
  address h (factors (BlockVariance.Reader.roots (q.readers (q.get s).1))) (q.get s).2

theorem atFrame (hn : 2 ≤ n) (q : RationalStop.Frame F n h S) (s : S) :
    ((q.timing hn).bs.map fun b => b.grade s) =
      (bank h false (labels q s)).map Fraction.read := by
  rw [RationalStop.Frame.timing,List.map_ofFn]
  unfold labels
  rw [← atStage hn (q.stage (q.get s).1)]
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_map,Stage.inner_length]
  · intro i hi hj
    rw [List.getElem_ofFn,List.getElem_map]
    rfl

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
