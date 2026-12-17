import ThinMatmul.BlockVarianceShear

/-!
# Group, block and window counts with all partial pieces

The interval order agrees with Dyadic.schedule, from small to large.
The bottom intervals form one exceptional group. Every other group
has at most σ intervals. Both subsequent partitions are performed
within the preceding pieces.
-/
namespace ThinMatmul.BlockVariance
universe u
variable {I : Type u} {k w n σ l : Nat}

private def split (w : Nat) : Nat → List I → List (List I)
  | 0, _ => []
  | fuel+1, a => if a = [] then [] else a.take w :: split w fuel (a.drop w)

private theorem split_spec (hw : 0 < w) (k : Nat) (a : List I) (ha : a.length ≤ k) :
    (split w k a).flatten = a ∧
    (∀ b ∈ split w k a, b.length ≤ w) ∧
    (split w k a).length*w ≤ a.length+w := by
  induction k generalizing a with
  | zero =>
    have := List.eq_nil_of_length_eq_zero (by omega : a.length = 0)
    subst a
    simp [split]
  | succ k ih =>
    by_cases h : a = []
    · subst a; simp [split]
    have t : (a.drop w).length ≤ k := by rw [List.length_drop]; omega
    obtain ⟨eq,small,count⟩ := ih _ t
    rw [split,ite_eq_right h]
    refine ⟨by rw [List.flatten_cons,eq,List.take_append_drop],?_,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|m
      · rw [List.length_take]; exact Nat.min_le_left _ _
      · exact small _ m
    · rw [List.length_cons,Nat.succ_mul]
      by_cases fit : w ≤ a.length
      · rw [List.length_drop] at count; omega
      · rw [List.drop_eq_nil_of_le (by omega : a.length ≤ w)]
        cases k <;> simp [split]

def parts (w : Nat) (a : List I) := split w a.length a

theorem parts_flat (hw : 0 < w) (a : List I) : (parts w a).flatten = a :=
  (split_spec hw _ a (Nat.le_refl _)).1

theorem parts_count (hw : 0 < w) (a : List I) :
    (parts w a).length*w ≤ a.length+w :=
  (split_spec hw _ a (Nat.le_refl _)).2.2

theorem parts_short (hw : 0 < w) (a : List I) (b : List I) (hb : b ∈ parts w a) :
    b.length ≤ w :=
  (split_spec hw _ a (Nat.le_refl _)).2.1 b hb

def refineParts (w : Nat) (groups : List (List I)) := groups.flatMap (parts w)

theorem refine_flat (hw : 0 < w) (groups : List (List I)) :
    (refineParts w groups).flatten = groups.flatten := by
  induction groups with
  | nil => rfl
  | cons a l ih =>
    change (parts w a ++ refineParts w l).flatten = _
    rw [List.flatten_append,parts_flat hw,ih,List.flatten_cons]

theorem refine_short (hw : 0 < w) (groups : List (List I))
    (b : List I) (hb : b ∈ refineParts w groups) : b.length ≤ w := by
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp hb
  exact parts_short hw a b h

theorem refine_count (hw : 0 < w) (groups : List (List I)) :
    (refineParts w groups).length*w ≤ groups.flatten.length + groups.length*w := by
  induction groups with
  | nil => simp [refineParts]
  | cons a l ih =>
    change (parts w a ++ refineParts w l).length*w ≤ _
    rw [List.length_append,Nat.add_mul,List.flatten_cons,List.length_append,List.length_cons,
      Nat.succ_mul l.length]
    have := parts_count hw a
    omega

def groups (n l σ : Nat) :=
  (List.range n).take l :: parts σ ((List.range n).drop l)
def splitBlocks (n l σ k : Nat) := refineParts (k^2) (groups n l σ)
def windows (n l σ k : Nat) := refineParts k (splitBlocks n l σ k)

theorem groups_flat (hσ : 0 < σ) (n l : Nat) : (groups n l σ).flatten = List.range n := by
  rw [groups,List.flatten_cons,parts_flat hσ,List.take_append_drop]

theorem groups_count (hσ : 0 < σ) (fit : σ ≤ n) (l : Nat) :
    (groups n l σ).length * σ ≤ 3*n := by
  have h := parts_count hσ ((List.range n).drop l)
  rw [List.length_drop,List.length_range] at h
  rw [groups,List.length_cons,Nat.succ_mul]
  omega

theorem split_count (hk : 0 < k) (step : k^2 ≤ σ) (fit : σ ≤ n) (l : Nat) :
    (splitBlocks n l σ k).length * k^2 ≤ 4*n := by
  have hp := Nat.pow_pos (n:=2) hk
  have hσ := Nat.lt_of_lt_of_le hp step
  have a := refine_count hp (groups n l σ)
  have b := Nat.le_trans (Nat.mul_le_mul_left _ step) (groups_count hσ fit l)
  rw [groups_flat hσ,List.length_range] at a
  unfold splitBlocks
  omega

theorem windows_count (hk : 0 < k) (step : k^2 ≤ σ) (fit : σ ≤ n) (l : Nat) :
    (windows n l σ k).length * k ≤ 5*n := by
  have hp := Nat.pow_pos (n:=2) hk
  have hσ := Nat.lt_of_lt_of_le hp step
  have a := refine_count hk (splitBlocks n l σ k)
  have b := Nat.le_trans (Nat.mul_le_mul_left _
    (show k ≤ k^2 by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hk))
    (split_count hk step fit l)
  have eq : (splitBlocks n l σ k).flatten = List.range n := by
    rw [splitBlocks,refine_flat hp,groups_flat hσ]
  rw [eq,List.length_range] at a
  unfold windows
  omega

/-- All transforms of one stage are partitioned independently. -/
theorem transform_count {d C : Nat} (hd : 0 < d) (hσ : 0 < σ)
    (stages : List (List I)) (number : stages.length * σ ≤ C*n)
    (factors : stages.flatten.length ≤ C*n*d) :
    (refineParts (d*σ) stages).length * σ ≤ 2*(C*n) := by
  have z := refine_count (Nat.mul_pos hd hσ) stages
  have h := Nat.mul_le_mul_right d number
  apply Nat.le_of_mul_le_mul_right _ hd
  rw [Nat.mul_assoc,Nat.mul_comm σ d,Nat.mul_assoc 2]
  rw [Nat.mul_assoc stages.length,Nat.mul_comm σ d] at h
  omega

end ThinMatmul.BlockVariance
