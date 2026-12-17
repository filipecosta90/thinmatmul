import BorderMass

/-! Drop small conditional classes before merging predecessors. The
loss bound is per entering state, regardless of its number of copies. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section
namespace ThinMatmul.Border
variable {I J : Type} [DecidableEq J] {s : ℕ}

theorem totalWeight.buckets [Fintype J] (key : I → J) (l : List I) (p : I → ℝ) :
    totalWeight l p = ∑ j, totalWeight (bucket key j l) p := by
  induction l with
  | nil => simp [totalWeight,bucket]
  | cons i l ih =>
    have e (j : J) : totalWeight (bucket key j (i::l)) p =
        (if key i = j then p i else 0) + totalWeight (bucket key j l) p := by
      by_cases t : key i = j <;> simp [bucket,t,totalWeight]
    simp_rw [e]
    rw [Finset.sum_add_distrib,← ih]
    simp [totalWeight]

theorem bucket.restrict (key : I → J) (l : List I) (h : J → Bool) (j : J) :
    bucket key j (l.filter fun i => h (key i)) = if h j then bucket key j l else [] := by
  induction l with
  | nil => simp [bucket]
  | cons i l ih =>
    by_cases e : key i = j
    · cases v : h j <;> simp [v,bucket,e] at ih ⊢ <;> exact ih
    · cases v : h j <;> cases k : h (key i) <;>
        simp [v,k,bucket,e] at ih ⊢ <;> exact ih

def substantial (key : I → J) (l : List I) (p : I → ℝ) (τ : ℝ) (j : J) :=
  decide (τ ≤ totalWeight (bucket key j l) p)

theorem cutoff [Fintype J] (key : I → J) (l : List I) (p : I → ℝ) {τ : ℝ} (low : 0 ≤ τ) :
    totalWeight l p ≤
      totalWeight (l.filter (fun i => substantial key l p τ (key i))) p +
      Fintype.card J * τ := by
  let h := substantial key l p τ
  refine (totalWeight.split l (fun i => h (key i)) p).le.trans (add_le_add le_rfl ?_)
  rw [totalWeight.buckets key]
  have e (j : J) :
      totalWeight (bucket key j (l.filter fun i => !h (key i))) p ≤ τ := by
    rw [bucket.restrict key l (fun k => !h k)]
    by_cases t : τ ≤ totalWeight (bucket key j l) p
    · rw [show h j = true from decide_eq_true t];exact low
    simpa [h,substantial,t] using (le_of_not_ge t)
  exact (Finset.sum_le_card_nsmul Finset.univ _ _ (fun j _ => e j)).trans_eq
    (by simp)

namespace Group
variable (g : Group s I J)
def classMass (i : I) (j : J) :=
  totalWeight (bucket (fun w => g.key (i,w)) j (g.paths i)) (g.series i).prob

def accept (τ : ℝ) (i : I) (j : J) := decide (τ ≤ g.classMass i j)

def threshold (τ : ℝ) : Group s I J :=
  { g with keep := fun i w => g.keep i w && g.accept τ i (g.key (i,w)) }

theorem paths_eq (τ : ℝ) (i : I) :
    (g.threshold τ).paths i =
      (g.paths i).filter (fun w => g.accept τ i (g.key (i,w))) := by
  unfold paths Series.selected threshold
  dsimp only
  rw [List.filter_filter]
  apply List.filter_congr
  intro w _
  exact Bool.and_comm ..

theorem charged [Fintype J] {τ : ℝ} (low : 0 ≤ τ) (i : I) :
    totalWeight (g.paths i) (g.series i).prob ≤
      totalWeight ((g.threshold τ).paths i) (g.series i).prob + Fintype.card J * τ := by
  rw [g.paths_eq]
  exact cutoff (fun w => g.key (i,w)) (g.paths i) (g.series i).prob low

theorem class_eq (τ : ℝ) (i : I) (j : J) :
    (g.threshold τ).classMass i j =
      if τ ≤ g.classMass i j then g.classMass i j else 0 := by
  unfold classMass
  rw [g.paths_eq]
  change totalWeight (bucket (fun w => g.key (i,w)) j _) (g.series i).prob = _
  rw [bucket.restrict (fun w => g.key (i,w)) (g.paths i) (g.accept τ i)]
  by_cases hf : τ ≤ g.classMass i j
  · rw [show g.accept τ i j = true from decide_eq_true hf,ite_eq_left rfl]
    exact (ite_eq_left hf).symm
  rw [show g.accept τ i j = false from decide_eq_false hf]
  exact (ite_eq_right hf).symm

theorem mass_of_hit (τ : ℝ) (i : I) (w : List Bool) (h : w ∈ (g.threshold τ).paths i) :
    τ ≤ (g.threshold τ).classMass i (g.key (i,w)) := by
  rw [paths_eq] at h
  have e : τ ≤ g.classMass i (g.key (i,w)) := of_decide_eq_true (List.mem_filter.mp h).2
  rw [g.class_eq,ite_eq_left e]
  exact e
end Group
end ThinMatmul.Border
