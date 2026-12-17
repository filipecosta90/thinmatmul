import SeedDiagonal
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Data.ZMod.Basic

/-! Uniform degree for the one-variable border formula. Interpolation
uses powers of the parameter in BorderVandermonde. Clear the scalar
denominators of the resulting rational formula once. Its degree works
in every characteristic except for the finitely many prime divisors
of this denominator. Each exception needs only its prime-field formula. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
namespace ThinMatmul.Border
open Polynomial
open scoped nonZeroDivisors
universe u v

def SeedTerms (F : Type u) [Field F] (b k r D : ℕ) :=
  ∃ (x : (Fin b × Fin b) → Fin r → F[X]) (y z : (Fin b × Fin k) → Fin r → F[X]) (h : ℕ),
    h ≤ D ∧ (∀ i t, (x i t).natDegree ≤ D) ∧ (∀ i t, (y i t).natDegree ≤ D) ∧
    (∀ i t, (z i t).natDegree ≤ D) ∧
    ∀ i j l, Lead h (∑ t, x i t * y j t * z l t)
      (if i.1 = l.1 ∧ i.2 = j.1 ∧ j.2 = l.2 then 1 else 0)

variable {b k r D H : ℕ} {F : Type u} [Field F] {E : Type v} [Field E]

theorem SeedTerms.changeField (s : SeedTerms F b k r D) (f : F →+* E) (le : D ≤ H) :
    SeedTerms E b k r H := by
  obtain ⟨x,y,z,h,hd,hx,hy,hz,lead⟩ := s
  refine ⟨fun i t => (x i t).map f,fun i t => (y i t).map f,fun i t => (z i t).map f,
    h,hd.trans le,fun i t => natDegree_map_le.trans ((hx i t).trans le),
    fun i t => natDegree_map_le.trans ((hy i t).trans le),
    fun i t => natDegree_map_le.trans ((hz i t).trans le),?_⟩
  intro i j l
  obtain ⟨tail,e⟩ := lead i j l
  refine ⟨tail.map f,?_⟩
  simpa only [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C,apply_ite f,map_zero,map_one] using
    congrArg (Polynomial.map f) e

private theorem finite_degree (rank : Ranked r (multiplication F b b k)) :
    ∃ D, SeedTerms F b k r D := by
  obtain ⟨x,y,z,h,lead⟩ := Ranked.iff.mp rank
  obtain ⟨a,ha⟩ := Finite.exists_le fun s : (Fin b × Fin b) × Fin r => (x s.1 s.2).natDegree
  obtain ⟨c,hc⟩ := Finite.exists_le fun s : (Fin b × Fin k) × Fin r => (y s.1 s.2).natDegree
  obtain ⟨e,he⟩ := Finite.exists_le fun s : (Fin b × Fin k) × Fin r => (z s.1 s.2).natDegree
  exact ⟨h+a+c+e,x,y,z,h,by omega,fun i t => (ha (i,t)).trans (by omega),
    fun i t => (hc (i,t)).trans (by omega),fun i t => (he (i,t)).trans (by omega),lead⟩

/-- The denominator of a finite family only has to clear the
coefficients on its supports. No exponent increases. -/
private theorem clear_leg {I : Type} [Finite I] (x : I → Fin r → ℚ[X]) :
    ∃ (a : ℤ) (X₀ : I → Fin r → ℤ[X]), a ≠ 0 ∧ ∀ i t,
      (X₀ i t).map (algebraMap ℤ ℚ) = C (a:ℚ) * x i t := by
  let J := Σ i : I, Σ t : Fin r, ↥(x i t).support
  obtain ⟨a,all⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun u : J => (x u.1 u.2.1).coeff u.2.2.val)
  have coeff (u : J) : ∃ z : ℤ, (algebraMap ℤ ℚ) z =
      (a.val:ℚ) * (x u.1 u.2.1).coeff u.2.2.val := by
    obtain ⟨z,hz⟩ := all u
    rw [Algebra.smul_def] at hz
    exact ⟨z,hz⟩
  choose v hv using coeff
  refine ⟨a.val,fun i t => ∑ u : ↥(x i t).support, C (v ⟨i,t,u⟩) * X^u.val,
    nonZeroDivisors.ne_zero a.property,?_⟩
  intro i t
  rw [Polynomial.map_sum]
  conv => rhs; arg 2; rw [(x i t).as_sum_support_C_mul_X_pow, ← Finset.sum_coe_sort]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by
    rw [Polynomial.map_mul,Polynomial.map_C,hv,map_mul,Polynomial.map_pow,Polynomial.map_X,mul_assoc]

private theorem shrink {a : ℤ} {P : ℤ[X]} {x : ℚ[X]}
    (h : P.map (algebraMap ℤ ℚ) = C (a:ℚ) * x) :
    P.natDegree ≤ x.natDegree := by
  rw [← natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ) P,h]
  exact natDegree_C_mul_le _ _

/-- The coefficient identity through h is integral. Reduction can
only destroy the desired leading coefficient at a divisor of a. -/
private theorem reduce_lead {h : ℕ} (P : ℤ[X]) (a : ℤ) (ha : (a:F) ≠ 0)
    (u : Prop) [Decidable u]
    (lead : Lead h (P.map (algebraMap ℤ ℚ)) (if u then (a:ℚ) else 0)) :
    Lead h (C (a:F)⁻¹ * P.map (algebraMap ℤ F)) (if u then 1 else 0) := by
  let target : F := if u then 1 else 0
  have dv : X^(h+1) ∣ (C (a:F)⁻¹ * P.map (algebraMap ℤ F) - X^h*C target) := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    have val : P.coeff j = if j = h then (if u then a else 0) else 0 := by
      apply IsFractionRing.injective ℤ ℚ
      rw [← coeff_map,lead.coeff j (by omega)]
      simp only [apply_ite (algebraMap ℤ ℚ),map_zero]
      rfl
    rw [coeff_sub,coeff_C_mul,coeff_map,val,coeff_X_pow_mul']
    by_cases eq : j = h
    · subst j
      by_cases hu : u <;> simp [target,hu,ha]
    · simp [eq,show ¬h ≤ j by omega]
  obtain ⟨T,e⟩ := dv
  exact ⟨T,by rw [← e]; unfold target; ring⟩

theorem SeedTerms.specialize (s : SeedTerms ℚ b k r D) :
    ∃ a : ℤ, a ≠ 0 ∧ ∀ (F : Type u) [Field F], (a:F) ≠ 0 → SeedTerms F b k r D := by
  obtain ⟨x,y,z,h,hd,hx,hy,hz,lead⟩ := s
  obtain ⟨a,P,ap,px⟩ := clear_leg x
  obtain ⟨c,Q,cp,qy⟩ := clear_leg y
  obtain ⟨e,U,ep,uz⟩ := clear_leg z
  let n := a*c*e
  refine ⟨n,mul_ne_zero (mul_ne_zero ap cp) ep,?_⟩
  intro F _ hn
  let f := algebraMap ℤ F
  refine ⟨fun i t => C (n:F)⁻¹ * (P i t).map f,fun i t => (Q i t).map f,
    fun i t => (U i t).map f,h,hd,?_,?_,?_,?_⟩
  · exact fun i t => (natDegree_C_mul_le ..).trans
      (natDegree_map_le.trans ((shrink (px i t)).trans (hx i t)))
  · exact fun i t => natDegree_map_le.trans ((shrink (qy i t)).trans (hy i t))
  · exact fun i t => natDegree_map_le.trans ((shrink (uz i t)).trans (hz i t))
  intro i j l
  let V := ∑ t, P i t * Q j t * U l t
  have factor : V.map (algebraMap ℤ ℚ) = C (n:ℚ) * (∑ t, x i t * y j t * z l t) := by
    unfold V n
    rw [Polynomial.map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by
      simp only [Polynomial.map_mul,px,qy,uz,Int.cast_mul,map_mul]
      ring
  have target : Lead h (V.map (algebraMap ℤ ℚ))
      (if i.1 = l.1 ∧ i.2 = j.1 ∧ j.2 = l.2 then (n:ℚ) else 0) := by
    rw [factor]
    simpa only [zero_add,mul_ite,mul_one,mul_zero] using (Lead.exact (n:ℚ)).mul (lead i j l)
  have answer := reduce_lead V n hn _ target
  have identity : (∑ t, C (n:F)⁻¹ * (P i t).map f * (Q j t).map f * (U l t).map f) =
      C (n:F)⁻¹ * V.map f := by
    simp only [V,Polynomial.map_sum,Polynomial.map_mul,Finset.mul_sum,mul_assoc]
  rw [identity]
  exact answer

/-- The seed hypothesis at universe u also supplies polynomial formulas
over the rational and finite prime fields. -/
private theorem prime_terms
    (rank : ∀ (F : Type u) [Field F], Ranked r (multiplication F b b k))
    (K : Type) [Field K] : ∃ D, SeedTerms K b k r D := by
  have lift : IsField (ULift.{u} K) := by
    refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
    intro x hx
    have nz : x.down ≠ 0 := fun h => hx (ULift.ext h)
    exact ⟨ULift.up x.down⁻¹, ULift.ext (mul_inv_cancel₀ nz)⟩
  let : Field (ULift.{u} K) := lift.toField
  obtain ⟨H,forms⟩ := finite_degree (rank (ULift.{u} K))
  exact ⟨H,forms.changeField ULift.ringEquiv.toRingHom le_rfl⟩

private theorem exceptional
    (rank : ∀ (F : Type u) [Field F], Ranked r (multiplication F b b k))
    (p : ℕ) (hp : Nat.Prime p) :
    ∃ H, ∀ (F : Type u) [Field F] [CharP F p], SeedTerms F b k r H := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact (1 < p) := ⟨hp.one_lt⟩
  have field : IsField (ZMod p) := by
    refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
    intro x hx
    obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective x
    have cop : a.Coprime p := (hp.coprime_iff_not_dvd.mpr
      (mt (CharP.cast_eq_zero_iff (ZMod p) p a).mpr hx)).symm
    exact ⟨(a : ZMod p)⁻¹,ZMod.coe_mul_inv_eq_one a cop⟩
  let : Field (ZMod p) := field.toField
  obtain ⟨H,terms⟩ := prime_terms rank (ZMod p)
  exact ⟨H,fun F _ _ => terms.changeField (ZMod.castHom (dvd_refl p) F) le_rfl⟩

/-- Take the maximum degree of one rational formula and one formula
for each prime divisor of its common denominator. -/
theorem uniform_seed_degree
    (rank : ∀ (F : Type u) [Field F], Ranked r (multiplication F b b k)) :
    ∃ D : ℕ, ∀ (F : Type u) [Field F], SeedTerms F b k r D := by
  obtain ⟨D,forms⟩ := prime_terms rank ℚ
  obtain ⟨a,ha,good⟩ := forms.specialize.{u}
  let Bad := {p : Fin (a.natAbs+1) // p.val.Prime ∧ p.val ∣ a.natAbs}
  choose H valid using fun p : Bad => exceptional rank p.val.val p.property.1
  obtain ⟨M,limit⟩ := Finite.exists_le H
  refine ⟨max D M,?_⟩
  intro F _
  by_cases h : (a:F) = 0
  · obtain ⟨p,hp⟩ := CharP.exists F
    have div : p ∣ a.natAbs := by
      have divz := (CharP.intCast_eq_zero_iff F p a).mp h
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr divz
    have prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right
      fun e => (Int.natAbs_ne_zero.mpr ha) (zero_dvd_iff.mp (e ▸ div))
    let i : Bad := ⟨⟨p,Nat.lt_succ_of_le (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) div)⟩,prime,div⟩
    exact (valid i F).changeField (RingHom.id F) ((limit i).trans (le_max_right ..))
  · exact (good F h).changeField (RingHom.id F) (le_max_left ..)

end ThinMatmul.Border
end
