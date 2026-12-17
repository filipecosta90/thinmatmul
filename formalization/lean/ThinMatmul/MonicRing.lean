import ThinMatmul.MonicShift

/-! The coefficient space of a monic quotient, as a commutative ring. -/

namespace ThinMatmul.Monic.Rule
open Lean.Grind ThinMatmul.SpareCopies
attribute [local instance] Semiring.natCast Ring.intCast
universe u
variable {K : Type u} [CommRing K] (r : Rule K)

structure E where
  val : r.V

omit [CommRing K] in
theorem ext {x y : r.E} (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congrArg E.mk h

def const (c : K) : r.E := ⟨r.constants c⟩

theorem constants_zero : r.constants 0 = fun _ => 0 := by
  funext i
  exact Semiring.zero_mul _

theorem constants_one : r.constants 1 = r.basis r.first := by
  funext i
  exact Semiring.one_mul _

def add (x y : r.E) : r.E := ⟨plus x.val y.val⟩
def neg (x : r.E) : r.E := ⟨opposite x.val⟩
def sub (x y : r.E) : r.E := r.add x (r.neg y)
def mul (x y : r.E) : r.E := ⟨r.act x.val y.val⟩

def npow (x : r.E) : Nat → r.E
  | 0 => r.const 1
  | n+1 => r.mul (npow x n) x

theorem scale_mul (x : r.E) (c : K) :
    (r.mul (r.const c) x).val = scale c x.val := r.act_constants c x.val

theorem const_add (a b : K) :
    r.const (a+b) = r.add (r.const a) (r.const b) := by
  apply r.ext
  funext i
  exact Semiring.right_distrib _ _ _

theorem const_mul (a b : K) :
    r.const (a*b) = r.mul (r.const a) (r.const b) := by
  apply r.ext
  rw [r.scale_mul]
  funext i
  exact Semiring.mul_assoc _ _ _

theorem const_neg (a : K) :
    r.const (-a) = r.neg (r.const a) := by
  apply r.ext
  funext i
  exact Ring.neg_mul _ _

theorem mul_comm (x y : r.E) : r.mul x y = r.mul y x := r.ext (r.act_comm ..)

instance ring : CommRing r.E where
  add := r.add
  sub := r.sub
  neg := r.neg
  mul := r.mul
  ofNat := fun n => ⟨r.const (n : K)⟩
  natCast := ⟨fun n => r.const (n : K)⟩
  intCast := ⟨fun i => r.const (i : K)⟩
  nsmul := ⟨fun n x => r.mul (r.const (n : K)) x⟩
  zsmul := ⟨fun i x => r.mul (r.const (i : K)) x⟩
  npow := ⟨r.npow⟩
  add_zero x := by
    apply r.ext
    change plus x.val (r.constants (↑(0 : Nat) : K)) = x.val
    rw [Semiring.natCast_zero,r.constants_zero]
    exact funext fun _ => Semiring.add_zero _
  add_comm x y := r.ext (funext fun _ => Semiring.add_comm _ _)
  add_assoc x y z := r.ext (funext fun _ => Semiring.add_assoc _ _ _)
  neg_add_cancel x := by
    apply r.ext
    change plus (opposite x.val) x.val = r.constants (↑(0 : Nat) : K)
    rw [Semiring.natCast_zero,r.constants_zero]
    exact funext fun _ => Ring.neg_add_cancel _
  sub_eq_add_neg _ _ := rfl
  mul_assoc x y z := r.ext (r.act_assoc ..)
  mul_one x := by
    apply r.ext
    change r.act x.val (r.constants (↑(1 : Nat) : K)) = x.val
    rw [Semiring.natCast_one,r.constants_one,r.act_basis]
  one_mul x := by
    apply r.ext
    change r.act (r.constants (↑(1 : Nat) : K)) x.val = x.val
    rw [r.act_comm,Semiring.natCast_one,r.constants_one,r.act_basis]
  mul_comm := r.mul_comm
  left_distrib x y z := r.ext ((r.act_linear x.val).add y.val z.val)
  right_distrib x y z := by
    apply r.ext
    change r.act (plus x.val y.val) z.val = plus (r.act x.val z.val) (r.act y.val z.val)
    rw [r.act_comm, r.act_comm x.val, r.act_comm y.val]
    exact (r.act_linear z.val).add _ _
  zero_mul x := by
    apply r.ext
    change r.act (r.constants (↑(0 : Nat) : K)) x.val = r.constants (↑(0 : Nat) : K)
    rw [Semiring.natCast_zero,r.act_constants,r.constants_zero]
    exact funext fun _ => Semiring.zero_mul _
  mul_zero x := by
    apply r.ext
    change r.act x.val (r.constants (↑(0 : Nat) : K)) = r.constants (↑(0 : Nat) : K)
    rw [r.act_comm,Semiring.natCast_zero,r.act_constants,r.constants_zero]
    exact funext fun _ => Semiring.zero_mul _
  pow_zero _ := congrArg r.const Semiring.natCast_one.symm
  pow_succ _ _ := rfl
  ofNat_succ n := by
    change r.const ((↑(n+1) : K)) = r.add (r.const n) (r.const (↑(1 : Nat) : K))
    rw [Semiring.natCast_add,r.const_add]
  neg_zsmul i x := by
    apply r.ext
    change (r.mul (r.const (↑(-i) : K)) x).val =
      opposite (r.mul (r.const (↑i : K)) x).val
    rw [r.scale_mul,r.scale_mul,Ring.intCast_neg]
    exact funext fun _ => Ring.neg_mul _ _
  zsmul_natCast_eq_nsmul n x := by
    change r.mul (r.const (↑(↑n : Int) : K)) x = r.mul (r.const (↑n : K)) x
    rw [Ring.intCast_natCast]
  intCast_ofNat n := by
    change r.const (↑(↑n : Int) : K) = r.const (↑n : K)
    rw [Ring.intCast_natCast]
  intCast_neg i := by
    change r.const (↑(-i) : K) = r.neg (r.const (↑i : K))
    rw [Ring.intCast_neg,r.const_neg]

end ThinMatmul.Monic.Rule
