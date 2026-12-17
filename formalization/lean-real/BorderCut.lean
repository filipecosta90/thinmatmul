import BorderVandermonde

/-! One binary split with the interval propagated as another convolution.
On the upper child x and z advance by the cut. A nonnegative monomial
degree on each row singles out the two agreeing children. -/
set_option autoImplicit false
set_option maxHeartbeats 230000
noncomputable section
namespace ThinMatmul.Border
open Polynomial
universe u
variable {K : Type u} [Field K] {A B D : Tensor K} {m n l : ℕ}

structure Tri (A B D : Tensor K) where
  low : Maps A B
  high : Maps A D
  left : ∀ x y z, A.form (low.x x) (low.y y) (low.z z) = C (B.val x y z)
  right : ∀ x y z, A.form (high.x x) (high.y y) (high.z z) = C (D.val x y z)
  zero : ∀ (x : A.L → K[X]) y z, A.form x (low.y y) (high.z z) = 0

def row {I J : Type} (f : I → K[X]) (j : J) (w : ℕ) (x : I × J) :=
  X^w * pair f (pt j) x

theorem row_form (A : Tensor K) (h l : ℕ) (f : A.L → K[X]) (g : A.M → K[X]) (r : A.R → K[X])
    (i : Fin h) (j : Fin l) (k : Fin (h+l-1)) (a b c : ℕ) :
    (A.prod (convolution K h l)).form (row f i a) (row g j b) (row r k c) =
      if i.val+j.val = k.val then X^(a+b+c)*A.form f g r else 0 := by
  refine ((A.prod (convolution K h l)).scale (X^a) (X^b) (X^c)
    (pair f (pt i)) (pair g (pt j)) (pair r (pt k))).trans ?_
  have form := A.prod_form (convolution K h l) f g r (pt i) (pt j) (pt k)
  rw [(convolution K h l).at_pt] at form
  rw [form,pow_add,pow_add]
  by_cases e : i.val+j.val = k.val <;> simp [e]

namespace Tri
variable (f : Tri A B D) (m n l : ℕ)

def cut : Maps (A.prod (convolution K (m+n) l))
    ((B.prod (convolution K m l)).sum (D.prod (convolution K n l))) where
  x
    | .inl x => row (f.low.x x.1) (⟨x.2.val,by omega⟩ : Fin (m+n)) 0
    | .inr x => row (f.high.x x.1) (⟨m+x.2.val,by omega⟩ : Fin (m+n)) (2*x.2.val+1)
  y
    | .inl y => row (f.low.y y.1) y.2 0
    | .inr y => row (f.high.y y.1) y.2 (2*m+2*y.2.val+1)
  z
    | .inl z => row (f.low.z z.1) (⟨z.2.val,by omega⟩ : Fin (m+n+l-1)) (2*(m+n+l+1))
    | .inr z => row (f.high.z z.1) (⟨m+z.2.val,by omega⟩ : Fin (m+n+l-1)) (2*(n+l-z.2.val))

theorem cut_valid : (f.cut m n l).valid (2*(m+n+l+1)) := by
  rintro (⟨x,i⟩|⟨x,i⟩) (⟨y,j⟩|⟨y,j⟩) (⟨z,k⟩|⟨z,k⟩)
  all_goals
    dsimp only [cut]
    erw [row_form]
    dsimp only [Tensor.sum,Tensor.prod,convolution]
  · rw [f.left]; simp only [Nat.zero_add]
    split
    · rw [mul_one]
      unfold Lead
      exact Agree.rfl _
    · rw [mul_zero]
      exact Lead.zero
  · rw [f.zero,mul_zero,ite_self]
    exact Lead.zero
  · split
    · exact Lead.higher (by omega) _
    · exact Lead.zero
  · split
    · exact Lead.higher (by omega) _
    · exact Lead.zero
  · split
    · exact Lead.higher (by omega) _
    · exact Lead.zero
  · rw [f.zero,mul_zero,ite_self]
    exact Lead.zero
  · split
    · exact Lead.higher (by omega) _
    · exact Lead.zero
  · rw [f.right]
    by_cases e : i.val + j.val = k.val
    · rw [ite_eq_left (by omega : m+i.val+j.val=m+k.val),ite_eq_left e,mul_one]
      have eq : 2*i.val+1+(2*m+2*j.val+1)+2*(n+l-k.val) = 2*(m+n+l+1) := by omega
      rw [eq]
      unfold Lead
      exact Agree.rfl _
    · simp only [ite_eq_right (by omega : ¬ m+i.val+j.val=m+k.val),ite_eq_right e,mul_zero]
      exact Lead.zero

include f in
theorem split : Deg (A.prod (convolution K (m+n) l))
    ((B.prod (convolution K m l)).sum (D.prod (convolution K n l))) :=
  ⟨_,_,f.cut_valid m n l⟩
end Tri
end ThinMatmul.Border
