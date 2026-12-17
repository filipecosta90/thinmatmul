import StraightIndependent
import StraightEmit
import StraightRename

namespace ThinMatmul.Straight
open MultiTensor (delta pick pair_sum mul_sum sum_mul congr_sum)
open ScanCircuit (sumOn)
open PacketRecovery (packet_swap)
open GroupedCopies (Target)
open IntegralList (ListForm)
open GroupedRect.Combine (Batch Keys blocks blocks_nd)
open FiniteFormula (grid grid_nd)
open Copies (major minor join_split sum_blocks)
open scoped Classical
variable {I x y k r e a b c u v : Nat}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (Copy I x y))
open IntegerGates (Plain)

def simultaneousCode (F : ListForm Int (Target I x y k) r e) (B : Batch F 1 1) : Sim I x y k :=
  ⟨_,Schedule.fin r,List.nodup_finRange _,
    Rename.relabel (Emit.lower B.first) Prod.snd (fun w => ((0,0),F.choose w)),
    Emit.lower B.right,Emit.lower B.decode⟩

theorem simultaneousCode_spec (F : ListForm Int (Target I x y k) r e) (ok : F.multiple id 1)
    (B : Batch F 1 1) (l : Plain B.first.gates) (m : Plain B.right.gates)
    (p : Plain B.decode.gates) :
    let Q := simultaneousCode F B
    Q.SimCorrect ∧ Q.products = r ∧
      Q.work = B.first.cost+B.right.cost+r+B.decode.cost := by
  obtain ⟨ha,ea⟩ := Emit.lower_spec _ l
  obtain ⟨hb,eb⟩ := Emit.lower_spec _ m
  obtain ⟨hc,ec⟩ := Emit.lower_spec _ p
  refine ⟨?_,Schedule.size_fin r,?_⟩
  · intro A B' o
    change (Emit.lower B.decode).eval (fun w =>
      (Rename.relabel (Emit.lower B.first) Prod.snd (fun w => ((0,0),F.choose w))).eval A w *
        (Emit.lower B.right).eval B' w) o = _
    simp only [Rename.eval_relabel,ea,eb,ec]
    refine Eq.trans ?_ (list_product F ok B A B' o)
    apply congrArg (fun z => B.decode.eval z o)
    funext w
    exact congrArg (· * _) (B.first_ok _ _ _)
  · simp only [simultaneousCode,Bilinear.work,Rename.relabel,List.length_map,ha,hb,hc,
      Bilinear.products,Schedule.size_fin]

theorem simultaneous (F : ListForm Int (Target I x y k) r e) (ok : F.multiple id 1)
    (B : Batch F 1 1) (l : Plain B.first.gates) (m : Plain B.right.gates)
    (p : Plain B.decode.gates) :
    ∃ Q : Sim I x y k, Q.SimCorrect ∧ Q.products = r ∧
      Q.work ≤ B.first.cost+B.right.cost+r+B.decode.cost := by
  obtain ⟨ok,terms,bill⟩ := simultaneousCode_spec F ok B l m p
  exact ⟨_,ok,terms,Nat.le_of_eq bill⟩

end ThinMatmul.Straight
