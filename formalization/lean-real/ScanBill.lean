import ScanLayers
import ScanPacket
import ScanReadback

set_option autoImplicit false

/-! Total work for Lemma A.1 over all batches and cyclic starts. -/
namespace ThinMatmul.SharedScan
noncomputable section
open scoped BigOperators Classical
variable {d m : ℕ} {I : Fin d → Type} [∀ i, Fintype (I i)] {γ R ρ : ℝ}

def work (hd : 0 < d) (s : ∀ i, I i → ℝ) (m L B : ℕ) (γ : ℝ) {χ : ℝ} (b : Pack d χ) :=
  batchCount B b.w * (b.E.cost * m^d +
    (∑ a ∈ Finset.range d, b.D * startCost hd s m L a) +
    96*b.w * (selected s γ * (d+1) * L))

theorem work_bound (hd : 0 < d) (s : ∀ i, I i → ℝ)
    (hp : 0 < ρ) (hs : ρ < 1) (hg : 0 < γ) (hr : γ ≤ R)
    (hm : ∀ i, (∑ r, Real.exp (s i r)) ≤ ρ * m) {L B : ℕ}
    (hl : 1 ≤ L) (hb : d ≤ B) (b : Pack d (γ/R)) :
    (work hd s m L B γ b : ℝ) ≤ 40000 * B * (m:ℝ)^d * L * R / ((1-ρ)^2 * γ) := by
  have hR := hg.trans_le hr
  have hc := div_pos hg hR
  have hc1 := (div_le_one hR).mpr hr
  unfold work
  push_cast
  refine le_trans (aggregate (V := (m:ℝ)^d) (L := L) (w := b.w) (B := B) (d := d)
    hp hs hc hc1 (by positivity) (by exact_mod_cast hl) (by positivity) (by positivity)
    (by positivity) (by positivity) (by exact_mod_cast b.hd)
    (by exact_mod_cast (batch_size b hb).2) b.slots ?_ ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast b.cost) (by positivity)
  · calc
      _ ≤ ∑ _ ∈ Finset.range d, (b.D:ℝ) * ((m:ℝ)^d * L / (1-ρ)^2) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (start_bound hd s hp hs hm L a) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  · exact mul_le_mul_of_nonneg_left (selected_bound s hp hs hg hm L) (by positivity)
  · exact le_of_eq (by simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring)

end
end ThinMatmul.SharedScan

/-! Count one factor call per distinct pair of retained row prefix and
unprocessed column suffix. The price of a call can depend on its depth. -/
namespace ThinMatmul.SharedScan
open scoped Classical
noncomputable section

variable {d : ℕ} {I : Fin d → Type} [∀ i, Fintype (I i)] {γ R ρ : ℝ}
  (hd : 0 < d) (s : ∀ i, I i → ℝ)

def bill (m B : ℕ) (γ : ℝ) {χ : ℝ} (b : Pack d χ)
    (cost : Fin d → ℕ → ℕ) (count : ℕ) :=
  batchCount B b.w * (b.E.cost * m^d +
    (∑ a ∈ Finset.range d, b.D * ∑ j ∈ Finset.range d,
      Fintype.card (Keys hd s m a j) * cost (axis hd (a+j)) j) +
    96*b.w * (selected s γ * count))

theorem bill_bound {m L B : ℕ}
    (hp : 0 < ρ) (hs : ρ < 1) (hg : 0 < γ) (hr : γ ≤ R)
    (hm : ∀ i, (∑ r, Real.exp (s i r)) ≤ ρ * m)
    (hl : 1 ≤ L) (hb : d ≤ B) (b : Pack d (γ/R))
    (cost : Fin d → ℕ → ℕ) (count : ℕ)
    (hcost : ∀ i j, cost i j ≤ m*L*(j+1)) (hc : count ≤ (d+1)*L) :
    (bill hd s m B γ b cost count : ℝ) ≤ 40000 * B * (m:ℝ)^d * L * R / ((1-ρ)^2 * γ) := by
  refine le_trans ?_ (work_bound hd s hp hs hg hr hm hl hb b)
  apply Nat.cast_le.mpr
  unfold bill work
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add
  · apply Nat.add_le_add_left
    apply Finset.sum_le_sum
    intro a _
    apply Nat.mul_le_mul_left
    rw [← start_cost_keys]
    exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hcost _ j)
  · apply Nat.mul_le_mul_left
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hc

def allowance (M D : ℕ) := 2*(M+1)*(D+1)^2

theorem allowance_pos (M D : ℕ) : 1 ≤ allowance M D := by
  unfold allowance
  exact Nat.succ_le_of_lt (by positivity)

theorem allowance_layer (m M D j : ℕ) {n : ℕ} (hn : n ≤ M) :
    layerWork m n D j ≤ m * allowance M D * (j+1) := by
  apply (layer_work m n D j).trans
  unfold allowance
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (by omega))))

theorem allowance_coeff (M D d : ℕ) : d*D+1 ≤ (d+1)*allowance M D := by
  have e : D+1 ≤ allowance M D := by
    unfold allowance
    rw [pow_two]
    exact le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      (Nat.le_mul_of_pos_left _ (by positivity))
  exact le_trans (by rw [Nat.mul_succ, Nat.succ_mul]; omega) (Nat.mul_le_mul_left (d+1) e)

end
end ThinMatmul.SharedScan
