import ResidueFinishXCost
import GradeParts

/-! Keep the two wire maps as explicit boundary maps of the record.
All positions and coefficients between these maps are computed from
the integer part of the grade record. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open Initial (radius)
open Initial.Replay (Decisions duplicate)
open Initial.Replay.GradeMeter (formIssue)
open ColumnX (Good stageOf)
open Population (ell)
variable {M n d b N : ℕ} {hm : 0 < M} {B : Type}

private theorem none_occupied {P : ℕ} (gs : StepList hm (Fin N) P) :
    exposed gs 0 = (List.replicate gs.length [],[]) := by
  simp [exposed,expected,IntegralLayers.cleared,Function.comp_def,List.map_const']

def Leaf (hm : 0 < M) (n d : ℕ) (f : Summary) (fs : StepList hm (Fin N) (Initial.width n)) :=
  ∃ (pre post : Fin N → Option (Fin N)) (core : StepList hm (Fin N) (Initial.width n)),
    fs = [Graded.wireFactor hm _ pre] ++ core ++ [Graded.wireFactor hm _ post] ∧
    buildShort hm n d f = exposed core f.occupied ∧ Holes core f.occupied ∧
    f.occupied ≤ N ∧ shortBill hm n d f ≤ shortLimit M n N

theorem issue (l : Axes hm) (a : Decisions l) (hn : 513 ≤ n) (hu : d ≤ n^5)
    (q : Good n l) (fit : l.length ≤ d*ell n^2)
    (e : B ≃ Fin b) (src dst : ColumnX.Address l B n d ↪ Fin N)
    (enough : b * ColumnX.padded n d * ColumnX.volume l ≤ N) :
    Leaf hm n d (formIssue l n d b) (ColumnX.issue l a hn q fit e src dst enough).fs := by
  let layout := ColumnX.layoutOf l a hn fit enough
  let pre := fun i => (layout.get i).bind (ColumnX.getInput l a hn q fit e src)
  let post := fun i => (ColumnX.getOutput l a hn q fit e dst i).map layout.put
  let core := (Initial.Replay.place layout
    (duplicate b (duplicate (ColumnX.suffix l n d) (stageOf l a q)))).fs
  obtain ⟨entry,off,room⟩ := short_placed l a hn q fit enough
  refine ⟨pre,post,core,?_,?_,off,room,short_price l a hn hu q fit enough⟩
  · change _ ++ (_ ++ _) = _ ++ _ ++ _
    exact (List.append_assoc ..).symm
  · unfold buildShort
    split
    · rename_i z
      rw [z,none_occupied]
      have v := List.Forall₂.length_eq (columns_emit l a q)
      rw [columns,program_length,IntegralLayers.cleared,List.length_map] at v
      have len : (formIssue l n d b).dims.length = l.length := List.length_map _
      simp only [core,Initial.Replay.place,duplicate,Parallel.repeatSteps,List.length_map,len,v]
    · exact entry
end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
