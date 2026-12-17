import SectionThreeRows

/-! Stop a triangular expansion at the first saved boundary.
The final group is charged even if its endpoint is far from the mean. -/
set_option autoImplicit false
namespace ThinMatmul.SectionThree
open Finset
noncomputable section
open scoped Classical
variable {d m k q : ℕ} {K : Type} [CommRing K] {σ : ℝ}

def boundary (d k j : ℕ) := univ.filter fun i : Fin d => i.val < j*k

theorem last_boundary (fit : d ≤ q*k) : boundary d k q = univ := by
  ext i
  simp only [boundary,mem_filter,mem_univ,true_and,iff_true]
  exact i.isLt.trans_le fit

theorem group (d k j : ℕ) : ∃ T : Finset (Fin d), T.card ≤ k ∧
    Disjoint T (boundary d k j) ∧ boundary d k (j+1) = T ∪ boundary d k j := by
  let T := univ.filter (fun i : Fin d => j*k ≤ i.val ∧ i.val < j*k+k)
  refine ⟨T,?_,?_,?_⟩
  · have h : T.card ≤ (range k).card := by
      apply card_le_card_of_injOn (fun i => i.val-j*k)
      · intro i hi
        have := (mem_filter.mp hi).2
        exact mem_range.mpr (by dsimp; omega)
      · intro i hi i' hi' e
        have := (mem_filter.mp hi).2
        have := (mem_filter.mp hi').2
        exact Fin.ext (by dsimp at e; omega)
    simpa using h
  · exact disjoint_left.mpr fun i h z => (not_lt.mpr (mem_filter.mp h).2.1) (mem_filter.mp z).2
  · ext i
    simp only [T,boundary,mem_filter,mem_union,mem_univ,true_and,Nat.succ_mul]
    omega

def Directed (σ : ℝ) (M : Fin m → Fin m → K) :=
  ∀ i j, i ≠ j → M i j ≠ 0 → 1 ≤ σ * (centered j - centered i)

theorem forward {M : Fin m → Fin m → K} (h : ∀ i j, j < i → M i j = 0) :
    Directed 1 M := by
  intro i j ne nz
  have lt := lt_of_le_of_ne (le_of_not_gt (fun e => nz (h i j e))) ne
  have x : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast lt
  unfold centered
  linarith

theorem backward {M : Fin m → Fin m → K} (h : ∀ i j, i < j → M i j = 0) :
    Directed (-1) M := by
  intro i j ne nz
  have lt := lt_of_le_of_ne (le_of_not_gt (fun e => nz (h i j e))) ne.symm
  have x : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast lt
  unfold centered
  linarith

theorem digit_step {M : Fin m → Fin m → K} (h : Directed σ M) {T : Finset (Fin d)}
    {r z : Word d m} (p : (∏ i, mask M T i (r i) (z i)) ≠ 0) :
    Ordered σ r z ∧ dist r z ≤ T.card := by
  have nz : ∀ i, mask M T i (r i) (z i) ≠ 0 :=
    fun i e => p (prod_eq_zero (mem_univ i) e)
  have mem : ∀ i, r i ≠ z i → i ∈ T := by
    intro i ne
    by_contra n
    exact nz i (by simp [mask,n,unit,ne])
  refine ⟨fun i e => h _ _ e ?_,card_le_card fun i hi => mem i (mem_filter.mp hi).2⟩
  simpa [mask,mem i e] using nz i

def sources (M : Fin m → Fin m → K) (d k : ℕ) (a : ℕ × Word d m) :=
  stage M (boundary d k a.1) a.2

def keys (k q : ℕ) (w : Word d m) :=
  ((range (q+1)) ×ˢ options w (3*k)).filter (fun e => e.1 = 0 ∨ far k e.2)

theorem key_count (hm : 0 < m) (k q : ℕ) (w : Word d m) :
    (keys k q w).card ≤ (q+1)*(2^d*m^(3*k)) := by
  apply (card_filter_le _ _).trans
  rw [card_product,card_range]
  exact Nat.mul_le_mul_left _ (option_count hm _ _)

theorem stopped {M : Fin m → Fin m → K} (hs : |σ| = 1) (h : Directed σ M)
    (k q : ℕ) (w : Word d m) :
    Represents (sources M d k) (keys k q w) (stage M (boundary d k q) w) := by
  have join : ∀ j ≤ q, ∀ v : Word d m, dist w v ≤ 3*k → (j = 0 ∨ far k v) →
      Represents (sources M d k) (keys k q w) (stage M (boundary d k j) v) := by
    intro j hj v hv far'
    exact from_entry (e := (j,v)) (by simp [keys,options,hj,hv,far'])
  have near : dist w w ≤ 3*k := by simp [dist]
  by_cases outside : far k w
  · exact join _ le_rfl _ near (.inr outside)
  suffices ∀ j ≤ q, ∀ v : Word d m, Ordered σ w v → dist w v ≤ 3*k →
      Represents (sources M d k) (keys k q w) (stage M (boundary d k j) v) from
    this q le_rfl w (fun _ ne => (ne rfl).elim) near
  intro j
  induction j with
  | zero => exact fun hj v _ hv => join _ hj v hv (.inl rfl)
  | succ j ih =>
    intro hj v ord hv
    by_cases hit : far k v
    · exact join _ hj v hv (.inr hit)
    obtain ⟨T,small,dis,eq⟩ := group d k j
    rw [eq]
    refine combine _ _ (peel M _ _ dis v) ?_
    intro z hz
    obtain ⟨move,len⟩ := digit_step h hz
    exact ih (by omega) z (ord.trans move) (within hs ord outside hit (len.trans small))

end
end ThinMatmul.SectionThree
