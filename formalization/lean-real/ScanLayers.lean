import ScanMass
import ScanRun

set_option autoImplicit false

/-! A scan visits each retained prefix for every choice of the unprocessed
columns. At depth j one column operation may use j+1 coefficients. -/
namespace ThinMatmul.SharedScan
noncomputable section
open scoped BigOperators Classical
variable {d m : ℕ} {I : Fin d → Type} [∀ i, Fintype (I i)]

def retained (s : ∀ i, I i → ℝ) (S : Finset (Fin d)) :=
  Fintype.card {r : (∀ i : ↥S, I i) // 0 ≤ ∑ i : ↥S, s i (r i)}

theorem retained_bound (s : ∀ i, I i → ℝ) {ρ : ℝ}
    (hm : ∀ i, (∑ r, Real.exp (s i r)) ≤ ρ * m) (S : Finset (Fin d)) :
    (retained s S : ℝ) ≤ (ρ * m)^S.card := by
  have e := mass_count (D := ↥S) (I := fun i => I i) (fun i => s i) (ρ * m) 0
    (fun i => hm i)
  rw [Fintype.card_coe, neg_zero, Real.exp_zero, mul_one] at e
  unfold retained
  refine le_trans (le_of_eq ?_) e
  congr 2
  exact Subsingleton.elim _ _

def startCost (hd : 0 < d) (s : ∀ i, I i → ℝ) (m L a : ℕ) :=
  ∑ j ∈ Finset.range d, retained s (axes hd a j) * m^(d-(j+1)) * (m*L*(j+1))

theorem start_bound (hd : 0 < d) (s : ∀ i, I i → ℝ) {ρ : ℝ}
    (hp : 0 < ρ) (hs : ρ < 1) (hm : ∀ i, (∑ r, Real.exp (s i r)) ≤ ρ * m)
    (L a : ℕ) : (startCost hd s m L a : ℝ) ≤ (m:ℝ)^d * L / (1-ρ)^2 := by
  unfold startCost
  push_cast
  calc
    _ ≤ ∑ j ∈ Finset.range d, (m:ℝ)^d * L * (((j:ℝ)+1) * ρ^j) := by
      apply Finset.sum_le_sum
      intro j hj
      have lt := Finset.mem_range.mp hj
      have h := retained_bound s hm (axes hd a j)
      rw [axes_size hd a lt.le] at h
      have p : (m:ℝ)^d = (m:ℝ)^j * m * (m:ℝ)^(d-(j+1)) := by
        rw [← pow_succ, ← pow_add, Nat.add_sub_of_le lt]
      refine le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)) ?_
      rw [p, mul_pow]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (weighted_geo hp hs d) (by positivity)

def selected (s : ∀ i, I i → ℝ) (γ : ℝ) :=
  Fintype.card {r : (∀ i, I i) // (d:ℝ)*γ ≤ ∑ i, s i (r i)}

theorem selected_bound (s : ∀ i, I i → ℝ) {ρ γ : ℝ} (hp : 0 < ρ) (hs : ρ < 1)
    (hg : 0 < γ) (hm : ∀ i, (∑ r, Real.exp (s i r)) ≤ ρ * m) (L : ℕ) :
    (selected s γ : ℝ) * ((d:ℝ)+1) * L ≤ (m:ℝ)^d * L / (1-ρ)^2 := by
  have rows : (selected s γ : ℝ) ≤ (ρ*m)^d :=
    (full_count s ρ γ hm).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hg.le))) d)
  calc
    _ ≤ (ρ*m)^d * ((d:ℝ)+1) * L := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right rows (by positivity)) (by positivity)
    _ = (m:ℝ)^d * L * (((d:ℝ)+1)*ρ^d) := by rw [mul_pow]; ring
    _ ≤ _ := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (final_term hp hs d) (by positivity)

end
end ThinMatmul.SharedScan

/-! One call applies the next factor to all its input columns and returns
all its output rows. Thus the next digit itself is absent from the key. -/
namespace ThinMatmul.SharedScan
noncomputable section
open scoped Classical
variable {d : ℕ} {I : Fin d → Type} (hd : 0 < d) (s : ∀ i, I i → ℝ)

abbrev Keys (m a j : ℕ) :=
  {r : ∀ i : ↥(axes hd a j), I i // 0 ≤ ∑ i : ↥(axes hd a j), s i (r i)} ×
  (↥((axes hd a (j+1))ᶜ) → Fin m)

section Count
variable [∀ i, Fintype (I i)]

theorem card_keys (m a : ℕ) {j : ℕ} (hj : j < d) :
    Fintype.card (Keys hd s m a j) = retained s (axes hd a j) * m^(d-(j+1)) := by
  unfold Keys
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Finset.card_compl,
    axes_size hd a hj, Fintype.card_fin, Fintype.card_fin]
  rfl

theorem start_cost_keys (m L a : ℕ) :
    (∑ j ∈ Finset.range d, Fintype.card (Keys hd s m a j) * (m*L*(j+1))) =
      startCost hd s m L a := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [card_keys hd s m a (Finset.mem_range.mp hj)]

end Count

variable {m : ℕ}

def key (a j : ℕ) (r : ∀ i, I i) (c : Fin d → Fin m)
    (h : 0 ≤ ∑ k ∈ axes hd a j, s k (r k)) : Keys hd s m a j :=
  (⟨fun i => r i, by
    exact (Finset.sum_coe_sort (axes hd a j) (fun k => s k (r k))).symm ▸ h⟩,
    fun k => c k)

theorem key_input {K : Type} [CommRing K] (f : ∀ i, (Fin m → K) → I i → K)
    (a : ℕ) (x : (Fin d → Fin m) → K) {j : ℕ} (hj : j < d)
    (r r' : ∀ i, I i) (c c' : Fin d → Fin m)
    (h : 0 ≤ ∑ k ∈ axes hd a j, s k (r k)) (h' : 0 ≤ ∑ k ∈ axes hd a j, s k (r' k))
    (eq : key hd s a j r c h = key hd s a j r' c' h') :
    (fun t => scan hd s f a x j r (Function.update c (axis hd (a+j)) t)) =
    (fun t => scan hd s f a x j r' (Function.update c' (axis hd (a+j)) t)) := by
  funext t
  apply scan_congr hd s f a x hj.le
  · intro k hk
    exact congrArg (fun y : Keys hd s m a j => y.1.val ⟨k,hk⟩) eq
  · intro k hk
    by_cases ne : k = axis hd (a+j)
    · subst k; simp
    · simp only [Function.update_of_ne ne]
      have mem : k ∈ (axes hd a (j+1))ᶜ := by simp [(axis_step hd a hj).2, ne, hk]
      exact congrArg (fun y : Keys hd s m a j => y.2 ⟨k,mem⟩) eq

end
end ThinMatmul.SharedScan

namespace ThinMatmul.SharedScan
open scoped Classical

/-- The next layer can be tabulated by one application of the factor per
key. Unused keys are given zero input, even if some row types are empty. -/
theorem shared_layer {d m : ℕ} {I : Fin d → Type} {K : Type} [CommRing K]
    (hd : 0 < d) (s : ∀ i, I i → ℝ) (f : ∀ i, (Fin m → K) → I i → K)
    (a : ℕ) (x : (Fin d → Fin m) → K) {j : ℕ} (hj : j < d) :
    ∃ V : Keys hd s m a j → Fin m → K, ∀ (r : ∀ i, I i) (c : Fin d → Fin m)
      (h : 0 ≤ ∑ k ∈ axes hd a j, s k (r k)),
      V (key hd s a j r c h) =
        (fun t => scan hd s f a x j r (Function.update c (axis hd (a+j)) t)) ∧
      scan hd s f a x (j+1) r c =
        f (axis hd (a+j)) (V (key hd s a j r c h)) (r (axis hd (a+j))) := by
  let W := {v : (∀ i, I i) × (Fin d → Fin m) // 0 ≤ ∑ k ∈ axes hd a j, s k (v.1 k)}
  let tag (v : W) := key hd s a j v.val.1 v.val.2 v.property
  let line (v : W) (t : Fin m) :=
    scan hd s f a x j v.val.1 (Function.update v.val.2 (axis hd (a+j)) t)
  let V (k : Keys hd s m a j) :=
    if e : ∃ v : W, tag v = k then line e.choose else 0
  refine ⟨V,?_⟩
  intro r c h
  have hit : ∃ v : W, tag v = key hd s a j r c h := ⟨⟨(r,c),h⟩,rfl⟩
  have value : V (key hd s a j r c h) =
      fun t => scan hd s f a x j r (Function.update c (axis hd (a+j)) t) := by
    rw [show V (key hd s a j r c h) = line hit.choose from dite_eq_left hit]
    exact key_input hd s f a x hj _ r _ c _ h hit.choose_spec
  exact ⟨value,by rw [value,scan]; simp only [ite_eq_left h]⟩

end ThinMatmul.SharedScan
