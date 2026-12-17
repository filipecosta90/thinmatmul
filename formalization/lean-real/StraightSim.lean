import StraightBatched
import ThinMatmul.GroupedRectCombineMaps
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
abbrev Copy := GroupedRect.Combine.Block
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (Copy I x y))

theorem sim_product (X : Input (Copy I x y)) (Y : Input (Copy I y k))
    (o : Copy I x k) :
    sumOn (blocks I x y).entries (fun i => X i *
      sumOn (blocks I y k).entries (fun j => Y j * (Target I x y k).coeff i j o)) =
    prodAt (fun i => X (o.1,i)) (fun j => Y (o.1,j)) o.2 := by
  change sumOn (PackedDigit.cross (List.finRange I) (grid x y).entries)
    (fun i => X i * sumOn (PackedDigit.cross (List.finRange I) (grid y k).entries)
      (fun j => Y j * (Target I x y k).coeff i j o)) = _
  simp only [pair_sum]
  refine Eq.trans ?_ (pick _ (List.nodup_finRange _) o.1 (List.mem_finRange _)
    (fun i => prodAt (fun r => X (i,r)) (fun r => Y (i,r)) o.2))
  apply congr_sum
  intro i _
  refine Eq.trans ?_ (congrArg (delta o.1 i * ·)
    (GroupedRect.rectangular_sum (fun j => X (i,j)) (fun l => Y (i,l)) o.2))
  rw [mul_sum]
  apply congr_sum
  intro z _
  rw [mul_sum]
  conv =>
    rhs
    arg 2
    rw [← pick _ (List.nodup_finRange _) i (List.mem_finRange _)
      (fun j => X (i,z) * sumOn (grid y k).entries (fun l =>
        Y (j,l) * (OuterBlocks.matrix Int x y k).coeff z l o.2))]
  rw [mul_sum]
  apply congr_sum
  intro j _
  simp only [mul_sum,Target,OuterBlocks.simultaneous,MultiTensor.Tensor.prod,MultiTensor.diag]
  apply congr_sum
  intro l _
  simp only [delta]
  grind

variable (F : ListForm Int (Target I x y k) r e)

def copyForm (X : Input (Copy I x y)) (t : Keys I x y e) :=
  sumOn (blocks I x y).entries (fun j => F.row t j * X j)

theorem form_entry (X : Input (Copy I x y)) (i : Copy I x y) : copyForm F X (.inl i) = X i := by
  refine Eq.trans ?_ (pick _ blocks_nd i ((blocks I x y).covers i) X)
  apply congr_sum
  intro j _
  simp only [ListForm.row,delta]
  grind

theorem list_product (ok : F.multiple id 1) (B : Batch F u v)
    (X : Input (Copy I x y)) (Y : Input (Copy I y k)) (o : Copy I x k) :
    B.decode.eval (fun w => copyForm F X (F.choose w) * B.right.eval Y w) o =
      prodAt (fun i => X (o.1,i)) (fun j => Y (o.1,j)) o.2 := by
  refine Eq.trans ?_ (sim_product X Y o)
  simp only [B.decode_ok,copyForm,B.right_ok,sum_mul,mul_sum]
  rw [packet_swap]
  conv => rhs; rw [packet_swap]
  apply congr_sum
  intro j hj
  rw [packet_swap]
  apply congr_sum
  intro i hi
  have h := ok i hi j hj o ((blocks I x k).covers o)
  simp only [id,Int.one_mul] at h
  rw [← h]
  unfold ListForm.coeff
  simp only [mul_sum]
  apply congr_sum
  intro l _
  grind

end ThinMatmul.Straight
