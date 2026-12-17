import ThinMatmul.BinarySlice
import ThinMatmul.BinaryBatch

/-! The explicit monomial lifts in C and the finite binary batch in D. -/
namespace ThinMatmul.BinarySplit
open Lean.Grind AddCommGroup AddCommMonoid ThinMatmul.PolynomialSplit
open ThinMatmul.Interpolate ThinMatmul.MultiTensor
universe u
variable {K : Type u} {n b c r p a s k : Nat}

theorem scatter [AddCommGroup K] {q : Poly K} (hq : Short ((n+1)*r) q)
    (i : Fin (n+1)) (j : Nat) :
    merge r n q 0 i j = if j < r then q (i.val*r+j) else 0 := by
  induction n generalizing q j with
  | zero =>
    have e : i = 0 := by omega
    rw [e]
    simp only [merge,PolynomialSplit.first,cons_zero,Fin.val_zero,Nat.zero_mul,Nat.zero_add]
    split
    · rfl
    · exact hq j (by rw [Nat.one_mul]; omega)
  | succ n ih =>
    have hd : Short ((n+1)*r) (drop r q) := by
      apply Short.dropped
      rw [← Nat.succ_mul]
      exact hq
    cases i using Fin.cases with
    | zero =>
      simp [merge,low,sub_eq_add_neg,neg_zero,add_zero]
    | succ i =>
      have hz : PolynomialSplit.first n (0:Poly K) = 0 := by
        funext t
        cases t using Fin.cases <;> simp [PolynomialSplit.first]
      have ht : tail (0:Rows K (n+1)) = 0 := rfl
      rw [merge,cons_succ,ht,show (0:Rows K (n+1)) 0 = 0 from rfl,hz,zero_add,ih hd]
      simp only [drop,Fin.val_succ,Nat.succ_mul]
      congr 2
      omega

theorem lift_entries [AddCommGroup K] (size : (n+1)*r = b+c) (z : Poly K)
    (i : Fin (n+1)) (j : Nat) :
    lift r n b c z i j =
      if j < r ∧ b ≤ i.val*r+j then z (b+c-1-(i.val*r+j)) else 0 := by
  have len : Short ((n+1)*r) (pack b c (0:Poly K) 0 z) := by
    intro k h
    simp [pack,show ¬ k < b by omega,show ¬ k < b+c by omega]
  have room : i.val*r+r ≤ b+c := by
    rw [← Nat.succ_mul,← size]
    exact Nat.mul_le_mul_right _ i.isLt
  rw [lift,scatter len]
  simp only [pack,zero_at]
  split <;> (try split) <;> (try split) <;> (try split) <;> first | rfl | omega

/-- Every ordinary position returns p+2 reader coordinates. The two
labels are represented by 0 and 3 to reuse the ordered-word API. -/
theorem batch [Field K] (I V : Nat) (size : (p+1)*r = b+c+a)
    (pos : 0 < k) (short : s ≤ k^8) (small : n ≤ 2^(21*k))
    (q : Fin (2^k+n-1) → K) (distinct : Function.Injective q) (w : Labels s)
    (hw : BinaryBatch.Binary w) :
    let d := digits w k
    1 ≤ T d (2^k) n ∧ T d (2^k) n ≤ 2^(165*k) ∧
    BatchCanonical.nextCopies I d (2^k) n =
      (2^k)^d * (I / (T d (2^k) n * (2^k+n-1)^d)) ∧
    BinaryBatch.nextDot V p d n w = V / (p+1)^s * n^d * (p+2)^((List.ofFn w).count 0) ∧
    Nonempty (Restriction (BatchCanonical.roots K I V s a b r)
      (BinaryBatch.children K I V p a b c d (2^k) n w)) := by
  obtain ⟨lo,_,rest⟩ := BinaryBatch.batch (laws K size) I V q distinct hw (digit_room w k)
  exact ⟨lo,copy_growth pos short small w,rest⟩

end ThinMatmul.BinarySplit
