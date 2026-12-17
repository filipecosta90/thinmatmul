import ChainCount
import ChainTicket
import ChainStageSingle

/-! A per-block allowance for the graded implementation. The actual
ticket determines how many times this allowance can be used. -/
namespace ThinMatmul.ChainRows.Prefix
variable {μ : ℕ} {plain : Bool}
open Population (ell r)
open PackedBranch (Job Group Shapes)
open PackedFourier (loan)
open SingleRun (Three)
open BudgetTransfer (Packed)
variable {n d A M L t : ℕ} {a : Three n d μ}
  {bs : List (List Job)} {U W : Shapes t}
  {g : Group t (n^50) bs (loan t n) U W}

def blockLimit (n A : ℕ) (_ : List Job) : Limit := ⟨n^A,A*ell n,0⟩

theorem bill_eq (bs : List (List Job)) :
    bill (blockLimit n A) bs = ⟨bs.length*n^A + 1,bs.length*(A*ell n)+1,0⟩ := by
  induction bs with
  | nil => simp [bill,wiring]
  | cons l bs ih =>
    change blockLimit n A l + bill (blockLimit n A) bs = _
    rw [ih,List.length_cons,Nat.succ_mul,Nat.succ_mul]
    change Limit.mk (n^A+(bs.length*n^A+1)) (A*ell n+(bs.length*(A*ell n)+1)) (0+0) = _
    congr 1 <;> omega

private theorem step_fit (hn : 513 ≤ n) (hm : 2*A+2 ≤ M) (len : bs.length * ell n ≤ 2*r n) :
    bs.length*n^A + 1 + 1 ≤ n^M := by
  have pos : 0 < n := by omega
  have h₁ := (Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans len
  have h₂ := (Population.mesh_size (show 257 ≤ n by omega)).2.1
  have k : bs.length + 2 ≤ n^2 := by rw [sq]; nlinarith
  have big := Nat.mul_le_mul_right (n^A) k
  rw [Nat.add_mul,← pow_add] at big
  have bound := Nat.pow_le_pow_right pos (show 2+A ≤ M by omega)
  have z : 0 < n^A := Nat.pow_pos pos
  omega

theorem within (b : Packed L a plain) (seen : Occurs g b.path.built.path) (hm : 2*A+2 ≤ M) :
    Within (blockLimit n A) bs (stageLimit n M) := by
  have hn := b.path.built.hn
  have len : bs.length * ell n ≤ 2*r n := b.path.matchJobs.short seen.mem
  have pos := (Population.mesh_size (show 257 ≤ n by omega)).1
  have v := Nat.mul_le_mul_left A len
  rw [← Nat.mul_assoc,Nat.mul_comm A bs.length,Nat.mul_assoc] at v
  have w := Nat.mul_le_mul_right (r n) hm
  rw [Nat.add_mul,Nat.mul_comm 2 A,Nat.mul_assoc] at w
  unfold Within
  rw [bill_eq]
  exact ⟨step_fit hn hm len,(show bs.length*(A*ell n)+1+1 ≤ M*r n by omega),Nat.zero_le _⟩

end ThinMatmul.ChainRows.Prefix
