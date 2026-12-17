import BoundaryTail
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Global
open Real Filter Topology
noncomputable section
variable {m n r : ℕ} {x y z C : ℝ}
open ThinMatmul.Dyadic
variable {b j u : ℕ}

def region (u b : ℕ) : ℕ → List Pair
  | 0 => []
  | j+1 => region u b j ++ band (visits (b+j) u) (stride (b+j) u) (visits (b+j) u)

theorem region_split (u b j : ℕ) :
    schedule u (b+j) = schedule u b ++ region u b j := by
  induction j with
  | zero => simp [region]
  | succ j ih => rw [Nat.add_succ,schedule,region,ih,List.append_assoc]

theorem region_path (u b j : ℕ) : Dyadic.Path (region u b j) (2^b) (2^(b+j)) := by
  induction j with
  | zero => exact .nil _
  | succ j ih =>
    have h := band_path (visits_pos (b+j) u) (stride_pos (b+j) u) (visits (b+j) u)
    rw [Nat.add_mul,(stride_spec (b+j) u).1,← Nat.mul_two,← Nat.pow_succ] at h
    exact ih.append h

theorem band_sum (hm : 0 < m) (r : ℕ) :
    (times ℝ (band m r m)).sum ≤ 1 := by
  have cap (l : List Pair) (le : ∀ p ∈ l, m < p.u) :
      (times ℝ l).sum ≤ (l.length:ℝ)*(1/m) := by
    induction l with
    | nil => simp [times]
    | cons p l ih =>
      have e := ih (fun i hi => le i (List.mem_cons_of_mem _ hi))
      have v : (m:ℝ) ≤ p.u := by exact_mod_cast (le p (by simp)).le
      have g : frac ℝ p ≤ 1/m := one_div_le_one_div_of_le (by positivity) v
      change frac ℝ p+(times ℝ l).sum ≤ _
      rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith
  have w := cap (band m r m) (fun p g => (band_range g).1)
  rw [band_length] at w
  exact w.trans_eq (by field_simp)

theorem region_sum (u b j : ℕ) :
    (times ℝ (region u b j)).sum ≤ j := by
  induction j with
  | zero => simp [times,region]
  | succ j ih =>
    rw [region,times,List.map_append,List.sum_append,Nat.cast_succ]
    exact add_le_add ih (band_sum (visits_pos ..) _)

theorem region_bound (g : b+j ≤ n) :
    (region u b j).length ≤ n*2^u ∧
    ∀ p ∈ region u b j, p.u ≤ 2*2^u := by
  have bound := steps u (b+j)
  rw [region_split,List.length_append] at bound
  refine ⟨by have := bound.trans (Nat.mul_le_mul_right (2^u) g);omega,?_⟩
  intro p e
  have h := (ordered u (b+j)).2
  rw [region_split] at h
  apply (h p (List.mem_append_right _ e)).trans
  unfold visits
  gcongr
  exact Nat.min_le_right ..

end
end ThinMatmul.Border.Global
