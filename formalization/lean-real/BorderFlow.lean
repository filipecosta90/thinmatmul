import BorderCutoff

/-! Finite pushforward through one group. The path and predecessor
representations coincide, including repeated histories and dependent
numbers of descendants. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace ThinMatmul.Border
variable {I J : Type} {s : ℕ}

theorem totalWeight.naturals (l : List I) (n : I → ℕ) :
    totalWeight l (fun i => (n i:ℝ)) = ((l.map n).sum : ℕ) := by
  unfold totalWeight
  induction l <;> simp_all

theorem totalWeight.right (l : List I) (w : I → ℝ) (x : ℝ) :
    totalWeight l (fun i => w i*x) = totalWeight l w*x := by
  simp_rw [mul_comm _ x]
  exact totalWeight.factor .. 

theorem totalWeight.single (l : List I) (p : I → ℝ) (pos : ∀ i ∈ l, 0 ≤ p i) (i : I)
    (hi : i ∈ l) : p i ≤ totalWeight l p := by
  exact List.single_le_sum (fun _ h => by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact pos a ha) _ (List.mem_map_of_mem hi)

def Stack.price (U : Stack I) (p : I → ℝ) (i : I) := (U.count i:ℝ)*p i

namespace Group
variable [DecidableEq J] (g : Group s I J) (U : Stack I)

def weight (p : I → ℝ) (z : I × List Bool) := p z.1*(g.series z.1).prob z.2
def send (p : I → ℝ) (j : J) :=
  totalWeight (bucket g.key j (g.edges U)) (g.weight p)

theorem send_eq (p : I → ℝ) (j : J) :
    g.send U p j = totalWeight U.keys (fun i => p i * g.classMass i j) := by
  rw [send,bucket,totalWeight.filter,edges,totalWeight.flats]
  apply totalWeight.eq
  intro i _
  rw [branches,totalWeight.map,classMass,bucket,totalWeight.filter,← totalWeight.factor]
  apply totalWeight.eq
  intro w _
  simp [weight,mul_ite]

theorem send_nonneg {p : I → ℝ} (positive : ∀ i ∈ U.keys, 0 ≤ p i) (j : J) :
    0 ≤ g.send U p j := by
  rw [send_eq]
  exact totalWeight.nonnegative _ (fun i hi => mul_nonneg (positive i hi)
    (totalWeight.nonnegative _ (fun w _ => (g.series i).positive_probability w)))

theorem compare {p q : I → ℝ} (h : ∀ i ∈ U.keys, p i ≤ q i) (j : J) :
    g.send U p j ≤ g.send U q j := by
  rw [send_eq,send_eq]
  exact totalWeight.mono _ fun i hi => mul_le_mul_of_nonneg_right (h i hi)
    (totalWeight.nonnegative _ (fun w _ => (g.series i).positive_probability w))

theorem factor (p : I → ℝ) (c : ℝ) (j : J) :
    g.send U (fun i => c*p i) j = c*g.send U p j := by
  rw [send_eq,send_eq,← totalWeight.factor]
  exact totalWeight.eq _ fun _ _ => mul_assoc ..

theorem send_all [Fintype J] (p : I → ℝ) :
    ∑ j, g.send U p j =
      totalWeight U.keys (fun i => p i * totalWeight (g.paths i) (g.series i).prob) := by
  unfold send
  rw [← totalWeight.buckets,edges,totalWeight.flats]
  refine totalWeight.eq _ ?_
  intro i _
  rw [branches,totalWeight.map,← totalWeight.factor]
  rfl

theorem over_key {i : I} (e : i ∈ U.keys) (j : J)
    {p : I → ℝ} (pos : ∀ i ∈ U.keys, 0 ≤ p i) :
    p i*g.classMass i j ≤ g.send U p j := by
  rw [send_eq]
  exact totalWeight.single _ (fun t => p t*g.classMass t j) (fun t ht => mul_nonneg (pos _ ht)
    (totalWeight.nonnegative _ (fun w _ => (g.series t).positive_probability w))) i e

theorem lower {p : I → ℝ} {q : J → ℝ} (j : J)
    (h : ∀ z ∈ g.edges U, g.key z = j → g.weight p z ≤ (g.number U z:ℝ)*q j) :
    g.send U p j ≤ (g.total U j:ℝ)*q j := by
  have e := totalWeight.mono (bucket g.key j (g.edges U))
    (p:=g.weight p) (q:=fun z => (g.number U z:ℝ)*q j) (fun z hz => by
      obtain ⟨hz,hj⟩ := List.mem_filter.mp hz
      exact h z hz (of_decide_eq_true hj))
  rw [totalWeight.right,totalWeight.naturals] at e
  exact e

theorem upper {p : I → ℝ} {q : J → ℝ} (j : J)
    (h : ∀ z ∈ g.edges U, g.key z = j → (g.number U z:ℝ)*q j ≤ g.weight p z) :
    (g.total U j:ℝ)*q j ≤ g.send U p j := by
  have e := totalWeight.mono (bucket g.key j (g.edges U))
    (q:=g.weight p) (p:=fun z => (g.number U z:ℝ)*q j) (fun z hz => by
      obtain ⟨hz,hj⟩ := List.mem_filter.mp hz
      exact h z hz (of_decide_eq_true hj))
  rw [totalWeight.right,totalWeight.naturals] at e
  exact e

end Group
end ThinMatmul.Border
