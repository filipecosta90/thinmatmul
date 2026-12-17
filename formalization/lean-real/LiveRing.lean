import IntegralAlgebra
namespace ThinMatmul.IntegralAlgebra
section
@[instance_reducible] def wiredRing (R : Type) [Lean.Grind.CommRing R] : CommRing R where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := Neg.neg
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := Lean.Grind.Semiring.add_assoc
  add_comm := Lean.Grind.Semiring.add_comm
  add_zero := Lean.Grind.Semiring.add_zero
  zero_add := fun x => (Lean.Grind.Semiring.add_comm _ x).trans (Lean.Grind.Semiring.add_zero x)
  sub_eq_add_neg := Lean.Grind.Ring.sub_eq_add_neg
  mul_assoc := Lean.Grind.Semiring.mul_assoc
  mul_comm := Lean.Grind.CommSemiring.mul_comm
  mul_one := Lean.Grind.Semiring.mul_one
  one_mul := Lean.Grind.Semiring.one_mul
  zero_mul := Lean.Grind.Semiring.zero_mul
  mul_zero := Lean.Grind.Semiring.mul_zero
  left_distrib := Lean.Grind.Semiring.left_distrib
  right_distrib := Lean.Grind.Semiring.right_distrib
  neg_add_cancel := Lean.Grind.Ring.neg_add_cancel

@[instance_reducible] def wiredLoc (R : Type) [Lean.Grind.CommRing R] (x : R) :=
  letI := wiredRing R
  (inferInstance : Lean.Grind.CommRing (Localization (Submonoid.powers x)))

attribute [local instance] Lean.Grind.Semiring.natCast

@[instance_reducible] def wired {M : ℕ} (hm : 0<M) : Lean.Grind.CommRing (K hm) :=
  wiredLoc (E M) (M:E M)

theorem wired_eq {M : ℕ} (hm : 0<M) : wired hm = (extension hm).ring := rfl
end
end ThinMatmul.IntegralAlgebra
