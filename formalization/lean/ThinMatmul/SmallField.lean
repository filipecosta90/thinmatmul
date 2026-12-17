import ThinMatmul.BaseChange

/-!
# A small subfield of any field

Expressions involving only integers and the field operations form
a type in the lowest universe. Quotienting these expressions by
equality in the given field makes their interpretation injective.
This supplies the source field for the finite construction even
when the target field lives in a higher universe.
-/

namespace ThinMatmul.SmallField
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast Field.zpow
universe u

inductive Expr where
  | integer (i : Int)
  | add (x y : Expr)
  | mul (x y : Expr)
  | neg (x : Expr)
  | inv (x : Expr)
  | power (x : Expr) (n : Int)

variable (K : Type u) [Field K]

def interpret : Expr → K
  | .integer i => (i : K)
  | .add x y => interpret x + interpret y
  | .mul x y => interpret x * interpret y
  | .neg x => -interpret x
  | .inv x => (interpret x)⁻¹
  | .power x n => (interpret x) ^ n

def same : Setoid Expr where
  r x y := interpret K x = interpret K y
  iseqv := ⟨fun _ => rfl,fun h => Eq.symm h,fun h j => Eq.trans h j⟩

def U : Type := Quotient (same K)

variable {K}

def val : U K → K := Quotient.lift (s := same K) (interpret K) (fun _ _ h => h)

theorem ext {x y : U K} (e : val x = val y) : x = y :=
  Quotient.inductionOn₂ x y
    (motive := fun a b => val (K := K) a = val (K := K) b → a = b)
    (fun _ _ h => Quotient.sound h) e

def unary (f : Expr → Expr) (g : K → K)
    (h : ∀ x, interpret K (f x) = g (interpret K x)) : U K → U K :=
  Quotient.lift (s := same K) (fun x => Quotient.mk (same K) (f x)) (by
    intro x y e
    apply Quotient.sound
    change interpret K (f x) = interpret K (f y)
    rw [h,h,show interpret K x = interpret K y from e])

def binary (f : Expr → Expr → Expr) (g : K → K → K)
    (h : ∀ x y, interpret K (f x y) = g (interpret K x) (interpret K y)) : U K → U K → U K :=
  Quotient.lift₂ (s₁ := same K) (s₂ := same K)
    (fun x y => Quotient.mk (same K) (f x y)) (by
      intro x y a b e d
      apply Quotient.sound
      change interpret K (f x y) = interpret K (f a b)
      rw [h,h,show interpret K x = interpret K a from e,show interpret K y = interpret K b from d])

instance : Add (U K) := ⟨binary .add (· + ·) (fun _ _ => rfl)⟩
instance : Mul (U K) := ⟨binary .mul (· * ·) (fun _ _ => rfl)⟩
instance : Neg (U K) := ⟨unary .neg (-·) (fun _ => rfl)⟩
instance : Inv (U K) := ⟨unary .inv (·⁻¹) (fun _ => rfl)⟩
instance : Sub (U K) := ⟨fun x y => x + -y⟩
instance : Div (U K) := ⟨fun x y => x * y⁻¹⟩
instance : IntCast (U K) := ⟨fun i => Quotient.mk (same K) (.integer i)⟩
instance : NatCast (U K) := ⟨fun n => ((n : Int) : U K)⟩
instance (n : Nat) : OfNat (U K) n := ⟨(n : U K)⟩
instance : SMul Nat (U K) := ⟨fun n x => (n : U K) * x⟩
instance : SMul Int (U K) := ⟨fun n x => (n : U K) * x⟩
instance : HPow (U K) Int (U K) :=
  ⟨fun x n => unary (fun y => .power y n) (· ^ n) (fun _ => rfl) x⟩

def power (x : U K) : Nat → U K
  | 0 => 1
  | n+1 => power x n * x

instance : HPow (U K) Nat (U K) := ⟨power⟩

@[simp] theorem val_add (x y : U K) : val (x+y) = val x + val y := by
  induction x,y using Quotient.inductionOn₂
  rfl

@[simp] theorem val_mul (x y : U K) : val (x*y) = val x * val y := by
  induction x,y using Quotient.inductionOn₂
  rfl

@[simp] theorem val_neg (x : U K) : val (-x) = -val x := by
  induction x using Quotient.inductionOn
  rfl

@[simp] theorem val_inv (x : U K) : val (x⁻¹) = (val x)⁻¹ := by
  induction x using Quotient.inductionOn
  rfl

@[simp] theorem val_power (x : U K) (n : Int) : val (x ^ n) = val x ^ n := by
  induction x using Quotient.inductionOn
  rfl

@[simp] theorem val_int (n : Int) : val (n : U K) = (n : K) := rfl
@[simp] theorem val_nat (n : Nat) : val (n : U K) = (n : K) := Ring.intCast_natCast n
@[simp] theorem val_zero : val (0 : U K) = 0 := (val_nat 0).trans Semiring.natCast_zero
@[simp] theorem val_one : val (1 : U K) = 1 := (val_nat 1).trans Semiring.natCast_one

instance : CommRing (U K) where
  add_zero _ := by apply ext; simp [Semiring.add_zero]
  add_comm _ _ := by apply ext; simp [Semiring.add_comm]
  add_assoc _ _ _ := by apply ext; simp [Semiring.add_assoc]
  mul_assoc _ _ _ := by apply ext; simp [Semiring.mul_assoc]
  mul_comm _ _ := by apply ext; simp [CommSemiring.mul_comm]
  mul_one _ := by apply ext; simp [Semiring.mul_one]
  one_mul _ := by apply ext; simp [Semiring.one_mul]
  left_distrib _ _ _ := by apply ext; simp [Semiring.left_distrib]
  right_distrib _ _ _ := by apply ext; simp [Semiring.right_distrib]
  zero_mul _ := by apply ext; simp [Semiring.zero_mul]
  mul_zero _ := by apply ext; simp [Semiring.mul_zero]
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    change (↑(n+1) : U K) = (n : U K) + 1
    apply ext
    simp only [val_nat,val_add,val_one,Semiring.natCast_succ]
  neg_add_cancel _ := by apply ext; simp [Ring.neg_add_cancel]
  sub_eq_add_neg _ _ := rfl
  neg_zsmul n x := by
    change (↑(-n) : U K)*x = -((n : U K)*x)
    apply ext
    simp [Ring.intCast_neg,Ring.neg_mul]
  intCast_neg n := by
    change (↑(-n) : U K) = -(n : U K)
    apply ext
    simp [Ring.intCast_neg]

instance : Field (U K) where
  div_eq_mul_inv _ _ := rfl
  zero_ne_one h := Field.zero_ne_one (show (0 : K) = 1 by
    exact val_zero.symm.trans ((congrArg val h).trans val_one))
  inv_zero := by apply ext; simp [Field.inv_zero]
  mul_inv_cancel := by
    intro x h
    have ne : val x ≠ 0 := fun e => h (ext (e.trans val_zero.symm))
    apply ext
    simp only [val_mul,val_inv,val_one,Field.mul_inv_cancel ne]
  zpow_zero x := by
    apply ext
    simp only [val_power,val_one,Field.zpow_zero]
  zpow_succ x n := by
    apply ext
    simp only [val_power,val_mul,Field.zpow_succ]
  zpow_neg x n := by
    apply ext
    simp only [val_power,val_inv,Field.zpow_neg]

def hom (K : Type u) [Field K] : Copies.Hom (U K) K :=
  ⟨val,val_one,val_add,val_mul⟩

theorem injective (K : Type u) [Field K] :
    Function.Injective (hom K).map := fun _ _ e => ext e

theorem exists_subfield (K : Type u) [Field K] :
    ∃ (U : Type) (_ : Field U), Nonempty (Copies.Hom U K) :=
  ⟨U K,inferInstance,⟨hom K⟩⟩

end ThinMatmul.SmallField
