import ResidueFinishXReserve

/-! Tabulate the interleaved physical ordinal once, then scan these
records using only integer comparisons. The external data for a leaf
are integer input and output assignments indexed by the ordinary
three-field address. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7500
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open Initial.Replay (Decisions)
open Initial.Replay.GradeMeter (dims formIssue)
open Population (ell)
open ColumnX (Good volume Address port layoutOf ordered padded)
open SingleRun.Spare (reserved)
variable {M n d b v N : ℕ} {hm : 0 < M} {B U : Type}

abbrev Triple := ℕ × ℕ × ℕ

def cached (N : ℕ) (ts : List Triple) (key val : Triple → ℕ) (i : Fin N) :=
  cut N ((ts.find? (fun u => decide (key u = i.val))).map val)

def wireFile (n d N b v : ℕ) (ds : List ℕ) (src dst : Point n d b v → ℕ) :=
  let ts := (points n d b v).entries.map fun p => (location ds p,src p,dst p)
  (cached N ts Prod.fst (fun u => u.2.1),cached N ts (fun u => u.2.2) Prod.fst)

theorem cached_map (s : Schedule U) (f : U → Triple) (key val : Triple → ℕ) :
    cached N (s.entries.map f) key val = link N s (key ∘ f) (val ∘ f) := by
  funext i
  simp only [cached,link,locate,List.find?_map,Option.map_map,Function.comp_def]

theorem wireFile_eq (n d N b v : ℕ) (ds : List ℕ) (src dst : Point n d b v → ℕ) :
    wireFile n d N b v ds src dst = bridges n d N b v ds src dst := by
  simp only [wireFile,cached_map,Function.comp_def]
  rfl

variable (l : Axes hm) (a : Decisions l) (hn : 513 ≤ n)
    (q : Good n l) (fit : l.length ≤ d*ell n^2) (e : B ≃ Fin b)
    (src dst : Address l B n d ↪ Fin N)
    (enough : b * padded n d * volume l ≤ N)

theorem wired_issue :
    let wires := wireFile n d N b (volume l) (dims l) (labels l a q e src) (labels l a q e dst)
    let core := Initial.Replay.place (layoutOf l a hn fit enough)
        (Initial.Replay.duplicate b (Initial.Replay.duplicate (ColumnX.suffix l n d)
          (ColumnX.stageOf l a q)))
    (ColumnX.issue l a hn q fit e src dst enough).fs =
      [Graded.wireFactor hm _ wires.1] ++ core.fs ++ [Graded.wireFactor hm _ wires.2] := by
  rw [wireFile_eq]
  exact issue_wires l a hn q fit e src dst enough

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
