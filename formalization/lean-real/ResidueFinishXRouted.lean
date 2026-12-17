import ResidueFinishXRoute

/-! Print the two wire arrays of an issue. The only external data
are its two assignments of source and destination ordinals. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7500
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open Initial.Replay (Decisions)
open Initial.Replay.GradeMeter (dims formIssue)
open Population (ell)
open ColumnX (Good volume Address port layoutOf ordered padded)
open SingleRun.Spare (reserved)
variable {M n d b v N : ℕ} {hm : 0 < M} {B U : Type}

def cut (N : ℕ) (o : Option ℕ) : Option (Fin N) :=
  o.bind fun y => if h : y < N then some ⟨y,h⟩ else none

theorem cut_val (o : Option (Fin N)) : cut N (o.map Fin.val) = o := by
  cases o with
  | none => rfl
  | some y => simp [cut]

def link (N : ℕ) (s : Schedule U) (key val : U → ℕ) :=
  fun i : Fin N => cut N (locate s key val i)

def bridges (n d N b v : ℕ) (ds : List ℕ) (src dst : Point n d b v → ℕ) :=
  let r := points n d b v
  (link N r (location ds) src,link N r dst (location ds))

variable (l : Axes hm) (a : Decisions l) (hn : 513 ≤ n)
    (q : Good n l) (fit : l.length ≤ d*ell n^2) (e : B ≃ Fin b)
    (src dst : Address l B n d ↪ Fin N)
    (enough : b * padded n d * volume l ≤ N)

def labels (f : Address l B n d ↪ Fin N) :=
  fun u => (f ((ordinal l a q e d).symm u)).val

theorem bridges_eq :
    bridges n d N b (volume l) (dims l) (labels l a q e src) (labels l a q e dst) =
      (inputPort l a hn q fit e src enough,outputPort l a hn q fit e dst enough) := by
  apply Prod.ext <;> funext i
  · have eq := locate_exact (points n d b (volume l)) (location (dims l)) (labels l a q e src)
      (inputPort l a hn q fit e src enough) (fun u => (src _).isLt)
      (pre_physical l a hn q fit e src enough) i
    simp only [bridges,link,eq,cut_val]
  · have bound (u : Point n d b (volume l)) : location (dims l) u < N := by
      rw [location_eq l a hn q fit e enough]
      exact Fin.isLt _
    have eq := locate_exact (points n d b (volume l)) (labels l a q e dst) (location (dims l))
      (outputPort l a hn q fit e dst enough) bound
      (post_physical l a hn q fit e dst enough) i
    simp only [bridges,link,eq,cut_val]

theorem issue_wires :
    let wires := bridges n d N b (volume l) (dims l) (labels l a q e src) (labels l a q e dst)
    let core := Initial.Replay.place (layoutOf l a hn fit enough)
        (Initial.Replay.duplicate b (Initial.Replay.duplicate (ColumnX.suffix l n d)
          (ColumnX.stageOf l a q)))
    (ColumnX.issue l a hn q fit e src dst enough).fs =
      [Graded.wireFactor hm _ wires.1] ++ core.fs ++ [Graded.wireFactor hm _ wires.2] := by
  dsimp only
  rw [bridges_eq l a hn q fit e src dst enough]
  exact (List.append_assoc ..).symm

theorem point_count (l : Axes hm) (enough : b * padded n d * volume l ≤ N) :
    (points n d b (volume l)).size ≤ N := by
  have sp : reserved n d ≤ padded n d := Nat.pow_le_pow_left (Nat.le_succ _) _
  simp only [points,Schedule.size_pair,Schedule.size_fin,← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left b sp)).trans enough

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
