import ThinMatmul.Descent

/-! A quadratic extension in every characteristic. The defining relation
is T² = T + c. An explicit inverse uses the conjugation T ↦ 1 − T. -/
namespace ThinMatmul.Extension
open Lean.Grind
universe u
variable {K : Type u}

structure Quad (c : K) where
  a : K
  b : K

namespace Quad
variable [Field K] {c : K}
attribute [local instance] Semiring.natCast Ring.intCast

omit [Field K] in
theorem ext {x y : Quad c} (h : x.a = y.a) (j : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

instance : Add (Quad c) := ⟨fun x y => ⟨x.a+y.a,x.b+y.b⟩⟩
instance : Neg (Quad c) := ⟨fun x => ⟨-x.a,-x.b⟩⟩
instance : Sub (Quad c) := ⟨fun x y => x + -y⟩
instance : Mul (Quad c) := ⟨fun x y =>
  ⟨x.a*y.a+c*x.b*y.b,x.a*y.b+x.b*y.a+x.b*y.b⟩⟩
instance : NatCast (Quad c) := ⟨fun i => ⟨i,0⟩⟩
instance : IntCast (Quad c) := ⟨fun i => ⟨i,0⟩⟩
instance (n : Nat) : OfNat (Quad c) n := ⟨(n : Quad c)⟩
instance : SMul Nat (Quad c) := ⟨fun n x => (n : Quad c) * x⟩
instance : SMul Int (Quad c) := ⟨fun n x => (n : Quad c) * x⟩

def power (x : Quad c) : Nat → Quad c
  | 0 => 1
  | n+1 => power x n * x

instance : HPow (Quad c) Nat (Quad c) := ⟨power⟩

@[simp] theorem addA (x y : Quad c) : (x+y).a = x.a+y.a := rfl
@[simp] theorem addB (x y : Quad c) : (x+y).b = x.b+y.b := rfl
@[simp] theorem mulA (x y : Quad c) : (x*y).a = x.a*y.a+c*x.b*y.b := rfl
@[simp] theorem mulB (x y : Quad c) : (x*y).b = x.a*y.b+x.b*y.a+x.b*y.b := rfl
@[simp] theorem negA (x : Quad c) : (-x).a = -x.a := rfl
@[simp] theorem negB (x : Quad c) : (-x).b = -x.b := rfl
@[simp] theorem zeroA : (0 : Quad c).a = 0 := Semiring.natCast_zero
@[simp] theorem zeroB : (0 : Quad c).b = 0 := rfl
@[simp] theorem oneA : (1 : Quad c).a = 1 := Semiring.natCast_one
@[simp] theorem oneB : (1 : Quad c).b = 0 := rfl

instance : CommRing (Quad c) where
  add_zero x := by apply ext <;> simp <;> grind
  add_comm x y := by apply ext <;> simp <;> grind
  add_assoc x y z := by apply ext <;> simp <;> grind
  mul_assoc x y z := by apply ext <;> simp <;> grind
  mul_one x := by apply ext <;> simp <;> grind
  one_mul x := by apply ext <;> simp <;> grind
  right_distrib x y z := by apply ext <;> simp <;> grind
  mul_zero x := by apply ext <;> simp <;> grind
  mul_comm x y := by apply ext <;> simp <;> grind
  left_distrib x y z := by apply ext <;> simp <;> grind
  zero_mul x := by apply ext <;> simp <;> grind
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    apply ext
    · change ((n+1 : Nat) : K) = (n : K) + (1 : Quad c).a
      rw [oneA,Semiring.natCast_add,Semiring.natCast_one]
    · exact (Semiring.add_zero _).symm
  neg_add_cancel x := by apply ext <;> simp <;> grind
  sub_eq_add_neg _ _ := rfl
  neg_zsmul n x := by
    change (⟨((-n : Int) : K),0⟩ : Quad c)*x = -((⟨(n:K),0⟩ : Quad c)*x)
    apply ext <;> simp [Ring.intCast_neg] <;> grind
  zsmul_natCast_eq_nsmul n x := by
    change (⟨((n:Int):K),0⟩ : Quad c)*x = (⟨(n:K),0⟩ : Quad c)*x
    rw [Ring.intCast_natCast]
  intCast_ofNat n := by
    apply ext
    · change ((Int.ofNat n):K) = (n:K)
      exact Ring.intCast_natCast n
    · rfl
  intCast_neg i := by
    apply ext
    · exact Ring.intCast_neg i
    · change (0:K) = -0; grind
end Quad
end ThinMatmul.Extension
