import ThinMatmul.MonicRing
import ThinMatmul.BaseChange

/-!
# Monomial coordinates

The constant coefficient retracts the inclusion of scalars. The
coefficients are actual coordinates for the monomial basis, with the
top power equal to the prescribed lower-degree linear combination.
-/

namespace ThinMatmul.Monic.Rule
open Lean.Grind ThinMatmul.Panel ThinMatmul.Copies
attribute [local instance] Semiring.natCast
universe u
variable {K : Type u} [CommRing K] (r : Rule K)

theorem zero_val : (0 : r.E).val = fun _ => 0 := by
  change r.constants (↑(0 : Nat) : K) = _
  rw [Semiring.natCast_zero,r.constants_zero]

theorem one_val : (1 : r.E).val = r.basis r.first := by
  change r.constants (↑(1 : Nat) : K) = _
  rw [Semiring.natCast_one,r.constants_one]

theorem add_val (x y : r.E) (i : Fin r.degree) :
    (x+y).val i = x.val i + y.val i := rfl

theorem const_val (x : r.E) (a : K) (i : Fin r.degree) :
    (x * r.const a).val i = x.val i * a := by
  rw [CommSemiring.mul_comm]
  exact (congrFun (r.scale_mul x a) i).trans (CommSemiring.mul_comm ..)

theorem val_total {I : Type} (l : List I) (f : I → r.E) (i : Fin r.degree) :
    (total l f).val i = total l (fun j => (f j).val i) := by
  induction l with
  | nil => rw [total_nil,r.zero_val]; rfl
  | cons a l ih => rw [total_cons,add_val,ih,total_cons]

def X : r.E := ⟨r.shift (r.basis r.first)⟩

theorem times_X (x : r.E) : (x * r.X).val = r.shift x.val :=
  (r.commute r.shift_linear (fun _ => rfl) x.val (r.basis r.first)).symm.trans
    (congrArg r.shift (r.act_basis x.val))

theorem X_power (n : Nat) : (r.X ^ n).val = r.power n (r.basis r.first) := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact r.one_val
  | succ n ih => rw [Semiring.pow_succ,r.times_X,ih]; rfl

theorem X_small (i : Fin r.degree) : (r.X ^ i.val).val = r.basis i :=
  (r.X_power _).trans (r.power_first _ i.isLt)

theorem X_top : (r.X ^ r.degree).val = r.rhs :=
  (r.X_power _).trans r.power_degree

theorem expand (x : r.E) :
    total (List.finRange r.degree) (fun i => r.X ^ i.val * r.const (x.val i)) = x := by
  apply r.ext
  funext j
  rw [r.val_total]
  refine Eq.trans ?_ ((total_delta _ (List.nodup_finRange _) j (x.val j)).trans
    (ite_eq_left (List.mem_finRange _)))
  apply total_congr
  intro i _
  rw [r.const_val,r.X_small]
  by_cases e : j = i
  · subst i; simp [basis,Semiring.one_mul]
  · simp [basis,e,Ne.symm e,Semiring.zero_mul]

theorem monic :
    r.X ^ r.degree =
      total (List.finRange r.degree) (fun i => r.X ^ i.val * r.const (r.rhs i)) := by
  exact (r.ext r.X_top).trans (r.expand ⟨r.rhs⟩).symm

def hom : Hom K r.E where
  map := r.const
  one := congrArg r.const Semiring.natCast_one.symm
  add := r.const_add
  mul := r.const_mul

def coordinates : Coordinates K r.E r.degree where
  embed := r.const
  mul := r.const_mul
  base i := r.X ^ i.val
  coord i x := x.val i
  add i x y := r.add_val x y i
  linear i x a := r.const_val x a i
  expand := r.expand
  index := r.first
  retract a := by
    change a * r.basis r.first r.first = a
    simp [basis,Semiring.mul_one]

end ThinMatmul.Monic.Rule
