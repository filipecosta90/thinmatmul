import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-! Polynomial coefficients modulo a power of the parameter.
The leading term may vanish at individual coordinates. -/
set_option autoImplicit false
namespace ThinMatmul.Border
open Polynomial
universe u
variable {K : Type u} [Field K] {r s : ℕ} {a b c d : K[X]}

def Agree (s : ℕ) (a b : K[X]) := ∃ p, a = b + X^s * p

theorem Agree.rfl (a : K[X]) : Agree s a a := ⟨0,by simp⟩
theorem Agree.trans (h : Agree s a b) (g : Agree s b c) : Agree s a c := by
  obtain ⟨p,rfl⟩ := h
  obtain ⟨q,rfl⟩ := g
  exact ⟨q+p,by ring⟩

theorem Agree.mul (h : Agree s a b) (d : K[X]) : Agree s (d*a) (d*b) := by
  obtain ⟨p,rfl⟩ := h
  exact ⟨d*p,by ring⟩

theorem Agree.sum {I : Type} [Fintype I] (f g : I → K[X])
    (h : ∀ i, Agree s (f i) (g i)) : Agree s (∑ i, f i) (∑ i, g i) := by
  choose p hp using h
  exact ⟨∑ i, p i, by simp_rw [hp,Finset.sum_add_distrib,Finset.mul_sum]⟩

theorem Agree.lower (h : Agree s a b) (le : r ≤ s) : Agree r a b := by
  obtain ⟨p,hp⟩ := h
  exact ⟨X^(s-r)*p,by rw [hp,← mul_assoc,← pow_add,Nat.add_sub_cancel' le]⟩

theorem Agree.raise (h : Agree s a b) (r : ℕ) : Agree (r+s) (X^r*a) (X^r*b) := by
  obtain ⟨p,rfl⟩ := h
  exact ⟨p,by rw [pow_add];ring⟩

def Lead (s : ℕ) (a : K[X]) (x : K) := Agree (s+1) a (X^s*C x)

theorem Lead.zero : Lead s (0 : K[X]) 0 := by
  unfold Lead
  simp only [map_zero,mul_zero]
  exact Agree.rfl _

theorem Lead.exact (x : K) : Lead 0 (C x) x := by
  unfold Lead
  rw [pow_zero,one_mul]
  exact Agree.rfl _

theorem Lead.higher (h : s < r) (a : K[X]) : Lead s (X^r*a) (0 : K) := by
  refine Agree.lower (s:=r) ?_ h
  exact ⟨a,by simp⟩

variable {x y : K}
theorem Lead.shift (h : Lead s a x) (r : ℕ) : Lead (r+s) (X^r*a) x := by
  unfold Lead
  rw [add_assoc,pow_add,mul_assoc]
  exact Agree.raise h r

theorem Lead.bump (h : Lead s a x) (le : s ≤ r) : Lead r (X^(r-s)*a) x := by
  simpa [Nat.sub_add_cancel le] using h.shift (r-s)

theorem Lead.mul (h : Lead r a x) (g : Lead s b y) : Lead (r+s) (a*b) (x*y) := by
  obtain ⟨p,rfl⟩ := h
  obtain ⟨q,rfl⟩ := g
  refine ⟨C x*q + C y*p + X*p*q,?_⟩
  rw [map_mul,pow_succ,pow_succ,pow_succ,pow_add]
  ring

noncomputable def delay (K : Type u) [Field K] (q : ℕ) : K[X] →+* K[X] :=
  eval₂RingHom C (X^q)

@[simp] theorem delay_X (q : ℕ) : delay K q X = X^q := by simp [delay]
@[simp] theorem delay_C (q : ℕ) (x : K) : delay K q (C x) = C x := by simp [delay]

theorem Lead.delay (h : Lead r a x) (q : ℕ) :
    Agree (q*(r+1)) (Border.delay K q a) (X^(q*r)*C x) := by
  obtain ⟨p,rfl⟩ := h
  exact ⟨Border.delay K q p,by simp [map_pow,← pow_mul]⟩

theorem Lead.coeff (h : Lead r a x) (i : ℕ) (le : i ≤ r) :
    a.coeff i = if i = r then x else 0 := by
  obtain ⟨p,rfl⟩ := h
  rw [coeff_add,coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_right (by omega : ¬ r+1 ≤ i),add_zero]
  by_cases e : i = r
  · simp [e]
  simp [e,show ¬ r ≤ i by omega]
end ThinMatmul.Border
