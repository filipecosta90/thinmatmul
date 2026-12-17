import ThinMatmul.Quadratic

namespace ThinMatmul.Extension
open Lean.Grind
universe u
variable {K : Type u} [Field K] {c : K}

def Missing (c : K) : Prop := ∀ a : K, a*a-a ≠ c

namespace Quad

def norm (x : Quad c) := x.a*(x.a+x.b) - c*x.b*x.b

theorem norm_ne (m : Missing c) (x : Quad c) (h : x ≠ 0) : x.norm ≠ 0 := by
  intro e
  unfold norm at e
  by_cases b : x.b = 0
  · apply h
    apply ext
    · rw [zeroA]
      apply Classical.byContradiction; intro a
      have t := Field.mul_inv_cancel a
      grind
    · rw [zeroB,b]
  · apply m (-x.a * x.b⁻¹)
    have t := Field.mul_inv_cancel b
    grind

instance : Inv (Quad c) :=
  ⟨fun x => ⟨(x.a+x.b)*x.norm⁻¹, -x.b*x.norm⁻¹⟩⟩
instance : Div (Quad c) := ⟨fun x y => x*y⁻¹⟩

@[simp] theorem invA (x : Quad c) : x⁻¹.a = (x.a+x.b)*x.norm⁻¹ := rfl
@[simp] theorem invB (x : Quad c) : x⁻¹.b = -x.b*x.norm⁻¹ := rfl

theorem zero_one : (0 : Quad c) ≠ 1 := by
  intro h
  have e := congrArg Quad.a h
  rw [zeroA,oneA] at e
  exact Field.zero_ne_one e

theorem cancel (m : Missing c) {x : Quad c} (h : x ≠ 0) : x*x⁻¹ = 1 := by
  have t := Field.mul_inv_cancel (norm_ne m x h)
  apply ext <;> simp only [mulA,mulB,invA,invB,oneA,oneB]
  · have e : x.norm = x.a*(x.a+x.b)-c*x.b*x.b := rfl
    grind
  · grind

theorem inv_zero : (0 : Quad c)⁻¹ = 0 := by
  apply ext <;> simp only [invA,invB,zeroA,zeroB] <;> grind

theorem inv_inv (m : Missing c) (x : Quad c) : (x⁻¹)⁻¹ = x := by
  by_cases h : x = 0
  · rw [h,inv_zero,inv_zero]
  have e := cancel m h
  have p : x⁻¹ ≠ 0 := by
    intro k
    rw [k,Semiring.mul_zero] at e
    exact zero_one e
  have t := cancel m p
  rw [← Semiring.one_mul ((x⁻¹)⁻¹),← e,Semiring.mul_assoc,t,Semiring.mul_one]

def intPow (x : Quad c) : Int → Quad c
  | .ofNat n => x^n
  | .negSucc n => (x^(n+1))⁻¹

instance : HPow (Quad c) Int (Quad c) := ⟨intPow⟩

abbrev field (m : Missing c) : Field (Quad c) where
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := zero_one
  inv_zero := inv_zero
  mul_inv_cancel := cancel m
  zpow_zero _ := rfl
  zpow_succ x n := Semiring.pow_succ x n
  zpow_neg x i := by
    cases i with
    | ofNat n =>
      cases n with
      | zero =>
        change (1 : Quad c) = 1⁻¹
        have t := cancel m (Ne.symm (zero_one (c:=c)))
        exact (Semiring.one_mul _).symm.trans t |>.symm
      | succ _ => rfl
    | negSucc n => exact (inv_inv m (x^(n+1))).symm

end Quad
end ThinMatmul.Extension
