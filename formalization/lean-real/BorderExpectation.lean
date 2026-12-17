import BorderIncrement

/-! Backward evaluation of a bounded terminal test. We do not need
an independence assumption or separate indexes for histories that
have already merged into a single state. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace ThinMatmul.Border
variable {I J : Type} {s : ℕ} {δ : ℝ}

namespace Series
variable (S : Series s)

def average (test : List Bool → ℝ) :=
  totalWeight ((S.policy ℚ).paths s) (fun w => S.prob w*test w)

theorem bounded {test : List Bool → ℝ} (bound : ∀ w, test w ≤ 1) : S.average test ≤ 1 :=
  (totalWeight.mono _ (fun w _ =>
    mul_le_of_le_one_right (S.positive_probability w) (bound w))).trans_eq S.probability

theorem filtered_average (keep : List Bool → Bool) (test next : List Bool → ℝ)
    (bound : ∀ w, test w ≤ 1)
    (retain : 1-δ ≤ totalWeight (S.selected keep) S.prob)
    (h : ∀ w ∈ S.selected keep, test w ≤ next w) :
    S.average test ≤ totalWeight (S.selected keep) (fun w => S.prob w*next w) + δ := by
  rw [average,totalWeight.split _ keep]
  refine add_le_add (totalWeight.mono _ (fun w hw =>
    mul_le_mul_of_nonneg_left (h w hw) (S.positive_probability w))) ?_
  refine (totalWeight.mono _ (fun w _ =>
    mul_le_of_le_one_right (S.positive_probability w) (bound w))).trans ?_
  change totalWeight (S.selected (fun i => !keep i)) S.prob ≤ _
  linarith only [S.filtered keep,retain]

end Series

namespace Group
variable [DecidableEq J] [Fintype J] (g : Group s I J)

theorem weighted (U : Stack I) (W : J → Box) (mass : I → ℝ) (test : J → ℝ) :
    totalWeight (g.reached U W).keys (fun j => g.send U mass j*test j) =
    totalWeight U.keys (fun i => mass i *
      totalWeight (g.paths i) (fun b => (g.series i).prob b * test (g.key (i,b)))) := by
  let p := fun z => g.weight mass z * test (g.key z)
  trans totalWeight (g.edges U) p
  · rw [totalWeight.fin _ (g.reached U W).distinct,totalWeight.buckets g.key]
    refine (Finset.sum_subset (Finset.subset_univ _)
      (f:=fun j => g.send U mass j*test j) ?_).trans ?_
    · intro j _ h
      rw [g.zero_outside U (W:=W) (by simpa using h),zero_mul]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [send,← totalWeight.right]
    exact totalWeight.eq _ (fun z hz => by
      have key : g.key z = j := of_decide_eq_true (List.mem_filter.mp hz).2
      simp only [p,key])
  rw [edges,totalWeight.flats]
  refine totalWeight.eq _ ?_
  intro i _
  rw [branches,totalWeight.map,← totalWeight.factor]
  exact totalWeight.eq _ (fun _ _ => mul_assoc ..)

end Group

def Law.test (L : Law I) (f : I → ℝ) := totalWeight L.U.keys (fun i => L.mass i*f i)

theorem Law.indicator (L : Law I) (take : I → Bool) :
    L.test (fun i => if take i then 1 else 0) = totalWeight (L.U.keys.filter take) L.mass := by
  simp [Law.test,totalWeight.filter,mul_ite]

theorem Law.expect [DecidableEq J] [Fintype J]
    {L : Law I} (pos : ∀ i ∈ L.U.keys, 0 ≤ L.mass i) (cap : L.total ≤ 1)
    (g : Group s I J) (W : J → Box) (q : J → ℝ) (τ : ℝ)
    (goal : I → List Bool → ℝ) (f : I → ℝ) (f' : J → ℝ)
    (low : 0 ≤ τ) (nn : 0 ≤ δ)
    (tail : ∀ i ∈ L.U.keys, 1 - (δ - Fintype.card J*τ) ≤
      totalWeight (g.paths i) (g.series i).prob)
    (bound : ∀ i ∈ L.U.keys, ∀ w, goal i w ≤ 1)
    (before : ∀ i ∈ L.U.keys, f i ≤ (g.series i).average (goal i))
    (after : ∀ i ∈ L.U.keys, ∀ w ∈ (g.threshold τ).paths i, goal i w ≤ f' (g.key (i,w))) :
    L.test f ≤ (L.step g τ W q).test f' + δ := by
  let e := g.threshold τ
  change _ ≤ totalWeight (e.reached L.U W).keys (fun j => e.send L.U L.mass j*f' j) + δ
  rw [e.weighted]
  have t : L.total*δ ≤ δ := mul_le_of_le_one_left nn cap
  refine le_trans ?_ (add_le_add le_rfl t)
  rw [Law.total,← totalWeight.right,← totalWeight.plus]
  refine totalWeight.mono _ ?_
  intro i hi
  have ok : 1 - δ ≤ totalWeight (e.paths i) (g.series i).prob := by
    dsimp [e]
    linarith only [g.charged low i,tail i hi]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ((before i hi).trans
    ((g.series i).filtered_average (e.keep i) _ (fun b => f' (g.key (i,b)))
      (bound i hi) ok (after i hi))) (pos i hi)

end ThinMatmul.Border
