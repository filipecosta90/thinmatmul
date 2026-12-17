import Mathlib.Data.Nat.ModEq
import ScanTensor
import Scans

set_option autoImplicit false

/-! A cyclic scan can use a different alphabet and score function at each digit. -/
namespace ThinMatmul.SharedScan
open CyclicScans
noncomputable section
variable {d : ℕ} {I : Fin d → Type}

def axis (hd : 0 < d) (k : ℕ) : Fin d := ⟨k%d, Nat.mod_lt k hd⟩

def axes (hd : 0 < d) (a j : ℕ) : Finset (Fin d) :=
  (Finset.range j).image fun k => axis hd (a+k)

theorem axis_inj (hd : 0 < d) (a : ℕ) {j : ℕ} (hj : j ≤ d) :
    Set.InjOn (fun k => axis hd (a+k)) (Finset.range j) := by
  intro x hx y hy e
  have h : x % d = y % d := Nat.ModEq.add_left_cancel' a
    (show a + x ≡ a + y [MOD d] from congrArg Fin.val e)
  rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hx) hj),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hy) hj)] at h

theorem axis_step (hd : 0 < d) (a : ℕ) {j : ℕ} (hj : j < d) :
    axis hd (a+j) ∉ axes hd a j ∧
      axes hd a (j+1) = insert (axis hd (a+j)) (axes hd a j) := by
  constructor
  · intro e
    obtain ⟨k,hk,h⟩ := Finset.mem_image.mp e
    have lt := Finset.mem_range.mp hk
    have he := axis_inj hd a (Nat.succ_le_of_lt hj)
      (x₁ := k) (Finset.mem_range.mpr (by omega)) (x₂ := j) (Finset.mem_range.mpr (by omega)) h
    omega
  · simp [axes, Finset.range_add_one]

theorem axes_size (hd : 0 < d) (a : ℕ) {j : ℕ} (hj : j ≤ d) :
    (axes hd a j).card = j := by
  rw [axes, Finset.card_image_of_injOn (axis_inj hd a hj), Finset.card_range]

theorem axes_full (hd : 0 < d) (a : ℕ) : axes hd a d = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [axes_size hd a le_rfl, Fintype.card_fin]

def scores (hd : 0 < d) (s : ∀ i, I i → ℝ) (r : ∀ i, I i) (k : ℕ) :=
  s (axis hd k) (r (axis hd k))

theorem score_sum (hd : 0 < d) (s : ∀ i, I i → ℝ) (r : ∀ i, I i)
    (a : ℕ) {j : ℕ} (hj : j ≤ d) :
    (∑ i ∈ axes hd a j, s i (r i)) =
      partialSum (fun k => scores hd s r (a+k)) j := by
  rw [axes, Finset.sum_image (axis_inj hd a hj)]
  clear hj
  induction j with
  | zero => simp [partialSum]
  | succ j ih => rw [Finset.sum_range_succ, partialSum, ih]; rfl

theorem successful (hd : 0 < d) (s : ∀ i, I i → ℝ) (r : ∀ i, I i)
    {a : ℕ} (ha : succeeds (scores hd s r) d a)
    {j : ℕ} (hj : j ≤ d) :
    0 ≤ ∑ i ∈ axes hd a j, s i (r i) := by
  rw [score_sum hd s r a hj]
  exact (succeeds_iff _ _ _).mp ha j hj

theorem enough_starts (hd : 0 < d) (s : ∀ i, I i → ℝ)
    {γ R : ℝ} (hR : 0 < R) (cap : ∀ i r, s i r ≤ R)
    (r : ∀ i, I i) (high : (d:ℝ)*γ ≤ ∑ i, s i (r i)) :
    ⌈(γ/R)*d⌉₊ ≤ (List.range d).countP (succeeds (scores hd s r) d) := by
  have h := score_sum hd s r 0 (j := d) le_rfl
  simp only [axes_full, Nat.zero_add] at h
  rw [h] at high
  have v := shared_scans (scores hd s r) d hR (fun _ => cap _ _) (by
    intro j
    have e : axis hd (d+j) = axis hd j := Fin.ext (Nat.add_mod_left _ _)
    unfold scores
    rw [e]) high
  apply Nat.ceil_le.mpr
  rw [div_mul_eq_mul_div, mul_comm γ]
  exact (div_le_iff₀ hR).mpr v

end
end ThinMatmul.SharedScan

/-! A scan computes only on rows with nonnegative prefix score.
The array at each depth is indexed by the processed rows and the unprocessed
columns. Its other coordinates can be discarded by scan_congr. -/
namespace ThinMatmul.SharedScan
open CyclicScans
noncomputable section
variable {d m : ℕ} {I : Fin d → Type} {K : Type} [CommRing K]
  (hd : 0 < d) (s : ∀ i, I i → ℝ)
  (f : ∀ i, (Fin m → K) → I i → K) (a : ℕ) (x : (Fin d → Fin m) → K)

def scan : ℕ → (∀ i, I i) → (Fin d → Fin m) → K
  | 0, _, c => x c
  | j+1, r, c =>
    let i := axis hd (a+j)
    if 0 ≤ ∑ k ∈ axes hd a j, s k (r k) then
      f i (fun t => scan j r (Function.update c i t)) (r i)
    else 0

theorem scan_congr {j : ℕ} (hj : j ≤ d) (r r' : ∀ i, I i) (c c' : Fin d → Fin m)
    (hr : ∀ i ∈ axes hd a j, r i = r' i) (hc : ∀ i ∉ axes hd a j, c i = c' i) :
    scan hd s f a x j r c = scan hd s f a x j r' c' := by
  induction j generalizing c c' with
  | zero =>
    have e : c = c' := funext fun i => hc i (by simp [axes])
    simp [scan, e]
  | succ j ih =>
    obtain ⟨_,e⟩ := axis_step hd a hj
    rw [e] at hr hc
    have prev : ∀ i ∈ axes hd a j, r i = r' i := fun i hi => hr i (Finset.mem_insert_of_mem hi)
    have sum : (∑ k ∈ axes hd a j, s k (r k)) = ∑ k ∈ axes hd a j, s k (r' k) :=
      Finset.sum_congr rfl fun k hk => congrArg (s k) (prev k hk)
    simp only [scan, sum, hr _ (Finset.mem_insert_self ..)]
    have h : ∀ t, scan hd s f a x j r (Function.update c (axis hd (a+j)) t) =
        scan hd s f a x j r' (Function.update c' (axis hd (a+j)) t) := by
      intro t
      apply ih (by omega) _ _ prev
      intro i hi
      by_cases hi' : i = axis hd (a+j)
      · subst i; simp
      · simp only [Function.update_of_ne hi']
        exact hc i (by simp [hi,hi'])
    simp only [h]

variable (A : ∀ i, I i → Fin m → K)

def applies (A : ∀ i, I i → Fin m → K) (f : ∀ i, (Fin m → K) → I i → K) :=
  ∀ i v r, f i v r = ∑ t, A i r t * v t

theorem scan_partial (hf : applies A f) (r : ∀ i, I i)
    (ha : succeeds (scores hd s r) d a) {j : ℕ} (hj : j ≤ d) (c : Fin d → Fin m) :
    scan hd s f a x j r c = partialRow A r x (axes hd a j) c := by
  induction j generalizing c with
  | zero => simp [scan, axes, partial_empty]
  | succ j ih =>
    obtain ⟨hi,e⟩ := axis_step hd a hj
    have h := successful hd s r ha (j := j) (by omega)
    have p := ih (by omega)
    simp only [scan, ite_eq_left h, hf _ _ _, p, e, partial_step A r x _ c hi]

def output (hm : 0 < m) (r : ∀ i, I i) :=
  scan hd s f a x d r (fun _ => ⟨0,hm⟩)

theorem output_eq (hf : applies A f) (hm : 0 < m) (r : ∀ i, I i)
    (ha : succeeds (scores hd s r) d a) :
    output hd s f a x hm r = evaluate A r x := by
  rw [output, scan_partial hd s f a x A hf r ha le_rfl, axes_full, partial_full]

end
end ThinMatmul.SharedScan
