import SeedDiagonal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! A field-uniform degree bound for finite polynomial formulas.
If the required degrees diverged along fields K n, a maximal quotient
of their product killing every finitely supported sequence would give a
counterexample. Finite systems of equalities descend to arbitrarily late
components. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
noncomputable section
namespace ThinMatmul.Border
open Filter Polynomial
universe u

def SeedTerms (F : Type u) [Field F] (b k r D : ℕ) :=
  ∃ (x : (Fin b × Fin b) → Fin r → F[X]) (y z : (Fin b × Fin k) → Fin r → F[X]) (h : ℕ),
    h ≤ D ∧ (∀ i t, (x i t).natDegree ≤ D) ∧ (∀ i t, (y i t).natDegree ≤ D) ∧
    (∀ i t, (z i t).natDegree ≤ D) ∧
    ∀ i j l, Lead h (∑ t, x i t * y j t * z l t)
      (if i.1 = l.1 ∧ i.2 = j.1 ∧ j.2 = l.2 then 1 else 0)

private abbrev along : Ultrafilter ℕ := Ultrafilter.of atTop

variable (K : ℕ → Type u) [∀ n, Field (K n)]

private def vanish : Ideal (∀ n, K n) where
  carrier := {f | ∀ᶠ n in (along : Filter ℕ), f n = 0}
  add_mem' := by
    intro x y hx hy
    change ∀ᶠ n in (along : Filter ℕ), x n + y n = 0
    filter_upwards [show ∀ᶠ n in (along : Filter ℕ), x n = 0 from hx,
      show ∀ᶠ n in (along : Filter ℕ), y n = 0 from hy] with n a b
    rw [a,b,add_zero]
  zero_mem' := Eventually.of_forall fun _ => rfl
  smul_mem' := by
    intro a x hx
    change ∀ᶠ n in (along : Filter ℕ), a n * x n = 0
    filter_upwards [show ∀ᶠ n in (along : Filter ℕ), x n = 0 from hx] with n e
    rw [e,mul_zero]

private theorem maximal : (vanish K).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨?_,?_⟩
  · intro h
    obtain ⟨n,e⟩ := (show ∀ᶠ n in (along : Filter ℕ), (1:K n) = 0 from h).exists
    exact one_ne_zero e
  intro J x le bad mem
  have ne : ∀ᶠ n in (along : Filter ℕ), x n ≠ 0 := Ultrafilter.eventually_not.mpr bad
  let y : ∀ n, K n := fun n => (x n)⁻¹
  have h : 1-y*x ∈ vanish K := by
    change ∀ᶠ n in (along : Filter ℕ), (1:K n) - (x n)⁻¹ * x n = 0
    filter_upwards [ne] with n e
    rw [inv_mul_cancel₀ e,sub_self]
  simpa only [sub_add_cancel] using J.add_mem (le h) (J.mul_mem_left y mem)

private theorem descend {P Q : (∀ n, K n)[X]}
    (h : P.map (Ideal.Quotient.mk (vanish K)) = Q.map (Ideal.Quotient.mk (vanish K))) :
    ∀ᶠ n in (along : Filter ℕ), P.map (Pi.evalRingHom K n) = Q.map (Pi.evalRingHom K n) := by
  have eq (i : ℕ) : ∀ᶠ n in (along : Filter ℕ), P.coeff i n = Q.coeff i n := by
    have e := congrArg (fun p => Polynomial.coeff p i) h
    rw [coeff_map,coeff_map] at e
    have u : ∀ᶠ n in (along : Filter ℕ), P.coeff i n - Q.coeff i n = 0 :=
      Ideal.Quotient.eq.mp e
    exact u.mono fun _ s => sub_eq_zero.mp s
  have all := (eventually_all_finset (P.support ∪ Q.support)
    (p := fun i n => P.coeff i n = Q.coeff i n)).mpr (fun i _ => eq i)
  filter_upwards [all] with n e
  apply Polynomial.ext
  intro i
  rw [coeff_map,coeff_map]
  by_cases m : i ∈ P.support ∪ Q.support
  · exact e i m
  · rw [notMem_support_iff.mp (mt (Finset.mem_union_left _) m),
      notMem_support_iff.mp (mt (Finset.mem_union_right _) m)]

private theorem late_bound {I J : Type} [Finite I] [Finite J]
    (P : I → J → (∀ n, K n)[X]) :
    ∀ᶠ n in (along : Filter ℕ), ∀ i j, ((P i j).map (Pi.evalRingHom K n)).natDegree ≤ n := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  exact ((eventually_ge_atTop (P i j).natDegree).filter_mono
    (Ultrafilter.of_le atTop)).mono (fun _ h => natDegree_map_le.trans h)

theorem uniform_seed_degree {b k r : ℕ}
    (rank : ∀ (F : Type u) [Field F], Ranked r (multiplication F b b k)) :
    ∃ D : ℕ, ∀ (F : Type u) [Field F], SeedTerms F b k r D := by
  classical
  by_contra! bad
  choose F field no using bad
  let : ∀ n, Field (F n) := field
  let J := vanish F
  let : J.IsMaximal := maximal F
  let : Field ((∀ n, F n) ⧸ J) := Ideal.Quotient.field J
  let π := Ideal.Quotient.mk J
  have lift := Polynomial.map_surjective π Ideal.Quotient.mk_surjective
  have forms := Ranked.iff.mp (rank ((∀ n, F n) ⧸ J))
  simp only [multiplication,Straight.Grid] at forms
  obtain ⟨x,y,z,h,lead⟩ := forms
  choose P px using fun i t => lift (x i t)
  choose Q qy using fun i t => lift (y i t)
  choose U uz using fun i t => lift (z i t)
  let e := Pi.evalRingHom F
  have step (i : Fin b × Fin b) (j l : Fin b × Fin k) :
      ∀ᶠ n in (along : Filter ℕ), Lead h
        (∑ t, (P i t).map (e n) * (Q j t).map (e n) * (U l t).map (e n))
        (if i.1 = l.1 ∧ i.2 = j.1 ∧ j.2 = l.2 then 1 else 0) := by
    obtain ⟨tail,ok⟩ := lead i j l
    obtain ⟨V,hv⟩ := lift tail
    let val : ∀ n, F n := if i.1 = l.1 ∧ i.2 = j.1 ∧ j.2 = l.2 then 1 else 0
    have eq : Polynomial.map π (∑ t, P i t * Q j t * U l t) =
        Polynomial.map π (X^h * C val + X^(h+1)*V) := by
      simp only [Polynomial.map_sum,Polynomial.map_mul,px,qy,uz,Polynomial.map_add,
        Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,hv]
      rw [ok]
      simp [val,apply_ite π]
    filter_upwards [descend F eq] with n hn
    refine ⟨V.map (e n),?_⟩
    simpa only [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_add,
      Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,val,apply_ite (e n),
      map_one,map_zero,e] using hn
  have all := eventually_all.mpr fun i =>
    eventually_all.mpr fun j => eventually_all.mpr fun l => step i j l
  have long : ∀ᶠ n in (along : Filter ℕ), h ≤ n :=
    (eventually_ge_atTop h).filter_mono (Ultrafilter.of_le atTop)
  obtain ⟨n,rows,hlen,hx,hy,hz⟩ := (all.and (long.and
    ((late_bound F P).and ((late_bound F Q).and (late_bound F U))))).exists
  exact no n ⟨fun i t => (P i t).map (e n),fun i t => (Q i t).map (e n),
    fun i t => (U i t).map (e n),h,hlen,hx,hy,hz,rows⟩

end ThinMatmul.Border
end
