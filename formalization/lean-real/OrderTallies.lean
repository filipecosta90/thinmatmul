import OrderDigitsCost
import OrderCoeff
import OrderSample

/-! Bit bounds for the unreduced integer combination. -/
namespace ThinMatmul.SmoothOrders.Select
variable {ι : Type} [DecidableEq ι] (f : ι → ℕ) {k : ℕ}

def divisions : List ι → ℕ
  | [] => 0
  | i :: l => (solve (f i) (joint f l).1).calls + divisions l

theorem joint_cost (l : List ι) (small : ∀ i, f i < 2^k) :
    divisions f l ≤ l.length*(2*k) := by
  induction l with
  | nil => simp [divisions]
  | cons i l ih =>
    rw [divisions,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (solve_calls _ (small i))

theorem joint_size (l : List ι) (small : ∀ i, 0 < f i ∧ f i < 2^k) :
    (joint f l).1 < 2^k ∧
      ∀ i, ((joint f l).2 i).natAbs ≤ 2^(((k+1)*(2*k)+1)*l.length) := by
  induction l with
  | nil => simp [joint]
  | cons i l ih =>
    have v := joint_divides f (i::l) i List.mem_cons_self
    refine ⟨(Nat.le_of_dvd (small i).1 v).trans_lt (small i).2,?_⟩
    intro j
    let a := (k+1)*(2*k)
    let B := 2^((a+1)*l.length)
    have bp : 0 < B := by unfold B; positivity
    obtain ⟨first,second⟩ := solve_bits (small i).2 ih.1
    rw [joint,List.length_cons,Nat.mul_succ,pow_add,pow_succ]
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul]
    have eq : B*(2^a*2) = 2^a*B+2^a*B := by ring
    rw [eq]
    apply Nat.add_le_add _ (Nat.mul_le_mul second (ih.2 j))
    split
    · exact first.trans (Nat.le_mul_of_pos_right _ bp)
    · simp

end ThinMatmul.SmoothOrders.Select
