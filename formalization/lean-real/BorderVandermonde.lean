import BorderRank
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-! Division-free interpolation. The points are powers of the parameter.
All functionals share the same nonzero denominator polynomial, whose first
nonzero coefficient can be normalized over any ground field. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ThinMatmul.Border
open Polynomial
universe u
variable {K : Type u} [Field K] {P : ℕ}

theorem first_term (p : K[X]) (h : p ≠ 0) :
    ∃ (r : ℕ) (a : K), a ≠ 0 ∧ Lead r p a := by
  classical
  have e : ∃ i, p.coeff i ≠ 0 := by
    by_contra! he
    exact h (Polynomial.ext fun i => by simp [he])
  let r := Nat.find e
  refine ⟨r,p.coeff r,Nat.find_spec e,?_⟩
  have dv : X^(r+1) ∣ (p - X^r*C (p.coeff r)) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_sub,coeff_X_pow_mul']
    by_cases eq : r ≤ i
    · have : i = r := by omega
      simp [this]
    simp [eq,show p.coeff i = 0 from not_ne_iff.mp (Nat.find_min e (show i < r by omega))]
  obtain ⟨b,hb⟩ := dv
  exact ⟨b,by rw [← hb]; ring⟩

def moment (q c : Fin P → K[X]) (d : ℕ) := ∑ i, c i * q i^d

theorem moment.step (q c : Fin P → K[X]) (a : K[X]) (d : ℕ) :
    moment q c (d+1) - a * moment q c d =
      moment q (fun i => c i * (q i - a)) d := by
  unfold moment
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [pow_succ];ring

theorem moment.add (q : Fin (P+1) → K[X]) (a : K[X]) (c : Fin P → K[X]) (d : ℕ) :
    moment q (Fin.cases a c) d =
      a*q 0^d + moment (fun i : Fin P => q i.succ) c d := by
  unfold moment
  rw [Fin.sum_univ_succ]
  simp

theorem moments (q : Fin P → K[X]) (distinct : Function.Injective q) :
    ∃ D : K[X], D ≠ 0 ∧ ∀ f : ℕ → K[X], ∃ c : Fin P → K[X],
      ∀ d < P, moment q c d = D * f d := by
  induction P with
  | zero => exact ⟨1,one_ne_zero,fun _ => ⟨Fin.elim0,fun d hd => by omega⟩⟩
  | succ n ih =>
    let p := q 0
    let z := fun i : Fin n => q i.succ
    let w := fun i => z i - p
    have nz : ∀ i, w i ≠ 0 := fun i => sub_ne_zero.mpr fun e =>
      Fin.succ_ne_zero i (distinct (show q i.succ = q 0 from e))
    obtain ⟨d,hd,smaller⟩ := ih z (fun _ _ e => Fin.succ_inj.mp (distinct e))
    let D := ∏ i, w i
    have nonzero : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => nz i)
    refine ⟨D*d,mul_ne_zero nonzero hd,?_⟩
    intro f
    obtain ⟨c,hc⟩ := smaller (fun k => f (k+1) - p * f k)
    let v := fun i => (∏ j ∈ Finset.univ.erase i, w j) * c i
    have cancel : (fun i => v i * (z i - p)) = fun i => D*c i := by
      funext i
      change ((_ * c i) * w i) = D*c i
      rw [mul_right_comm,Finset.prod_erase_mul _ w (Finset.mem_univ _)]
    let head := D*d*f 0 - ∑ i, v i
    refine ⟨Fin.cases head v,fun k hk => ?_⟩
    rw [moment.add]
    change head*p^k + moment z v k = D*d*f k
    induction k with
    | zero => simp [head,moment]
    | succ k prev =>
      have e := moment.step z v p k
      rw [cancel,show moment z (fun i => D*c i) k = D * moment z c k by
        simp [moment,Finset.mul_sum,mul_assoc],hc k (by omega)] at e
      have h := prev (by omega)
      rw [pow_succ]
      linear_combination e + p*h

theorem points (K : Type u) [Field K] (P : ℕ) :
    Function.Injective (fun i : Fin P => (X:K[X])^i.val) := by
  intro i j e
  have := congrArg natDegree e
  simp only [natDegree_X_pow] at this
  exact Fin.ext this

theorem interpolate (K : Type u) [Field K] (P : ℕ) :
    ∃ (r : ℕ) (q : Fin P → K[X]) (c : ℕ → Fin P → K[X]), ∀ d < P, ∀ z,
      Lead r (moment q (c z) d) (if d = z then (1:K) else 0) := by
  let q := fun i : Fin P => (X:K[X])^i.val
  obtain ⟨D,hD,work⟩ := moments q (points K P)
  obtain ⟨r,a,ha,h⟩ := first_term _ hD
  let f := fun z d : ℕ => if d = z then C a⁻¹ else (0:K[X])
  choose c valid using fun z => work (f z)
  refine ⟨r,q,c,fun d hd z => ?_⟩
  rw [valid z d hd]
  by_cases e : d = z
  · have eq := h.mul (Lead.exact a⁻¹)
    simpa [f,e,ha] using eq
  simp [f,e,Lead.zero]

@[reducible] def convolution (K : Type u) [Field K] (m n : ℕ) : Tensor K where
  L := Fin m
  M := Fin n
  R := Fin (m+n-1)
  val i j k := if i.val + j.val = k.val then 1 else 0

theorem convolution_rank (K : Type u) [Field K] (m n : ℕ) :
    Ranked (m+n-1) (convolution K m n) := by
  obtain ⟨r,q,c,ok⟩ := interpolate K (m+n-1)
  refine Ranked.iff.mpr ⟨fun i x => q x ^ i.val,fun j x => q x ^ j.val,fun k => c k.val,r,?_⟩
  intro i j k
  have lk : i.val + j.val < m+n-1 := by omega
  have e := ok _ lk k.val
  unfold moment at e
  simp_rw [pow_add,mul_comm (c _ _)] at e
  exact e
end ThinMatmul.Border
