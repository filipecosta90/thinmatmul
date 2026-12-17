import ThinMatmul.BlockVarianceGroups

/-!
# The sum of the variance parameters in Appendix G

Charge one test to each block, six to the signed shears of each
window and six to each group of transform factors. We allow all
six root runs to pay for every interval separately. Signed wiring
steps carry no new grade.
-/
namespace ThinMatmul.BlockVariance
universe u
variable {I : Type u} {n k σ d C : Nat}

/-- The ceiling square root for positive σ. -/
def transformTau (σ : Nat) := Nat.sqrt (σ-1)+1

theorem transform_cover (σ : Nat) : σ ≤ (transformTau σ)^2 := by
  have h := Nat.lt_succ_sqrt (σ-1)
  rw [Nat.succ_eq_add_one] at h
  rw [transformTau,Nat.pow_two]
  omega

theorem transform_weight (step : k^2 ≤ σ) : transformTau σ * k ≤ 2*σ := by
  have t : k ≤ σ := Nat.le_trans (Nat.le_self_pow (by decide) k) step
  have h : Nat.sqrt (σ-1)*k ≤ σ := by
    by_cases e : Nat.sqrt (σ-1) ≤ k
    · rw [Nat.pow_two] at step
      exact Nat.le_trans (Nat.mul_le_mul_right k e) step
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega))
        (Nat.le_trans (Nat.sqrt_le (σ-1)) (Nat.sub_le _ _))
  rw [transformTau,Nat.succ_mul]
  omega

def blockTests (n l σ k : Nat) :=
  List.replicate (6*(splitBlocks n l σ k).length) (2*k)

def windowTests (n l σ k : Nat) :=
  List.replicate (6*(6*(windows n l σ k).length)) 2

def transformTests (d σ : Nat) (stages : List (List I)) :=
  List.replicate (6*(refineParts (d*σ) stages).length) (transformTau σ)

def tests (n l σ k d : Nat) (stages : List (List I)) :=
  blockTests n l σ k ++ windowTests n l σ k ++ transformTests d σ stages

theorem positive (hk : 0 < k) (l : Nat) (stages : List (List I)) (t : Nat)
    (ht : t ∈ tests n l σ k d stages) : 0 < t := by
  simp only [tests,blockTests,windowTests,transformTests,List.mem_append,List.mem_replicate] at ht
  unfold transformTau at ht
  omega

theorem block_weight (hk : 0 < k) (step : k^2 ≤ σ) (fit : σ ≤ n) (l : Nat) :
    (blockTests n l σ k).sum * k ≤ 48*n := by
  rw [blockTests,List.sum_replicate_nat]
  have h := Nat.mul_le_mul_left 12 (split_count hk step fit l)
  rw [Nat.pow_two] at h
  rw [show 48 = 12*4 by decide,Nat.mul_assoc 12 4]
  refine Nat.le_trans (Nat.le_of_eq ?_) h
  rw [show 12 = 6*2 by decide]
  ac_rfl

theorem window_weight (hk : 0 < k) (step : k^2 ≤ σ) (fit : σ ≤ n) (l : Nat) :
    (windowTests n l σ k).sum * k ≤ 360*n := by
  rw [windowTests,List.sum_replicate_nat]
  have h := Nat.mul_le_mul_left 72 (windows_count hk step fit l)
  rw [show 360 = 72*5 by decide,Nat.mul_assoc 72 5]
  refine Nat.le_trans (Nat.le_of_eq ?_) h
  rw [show 72 = 6*6*2 by decide]
  ac_rfl

theorem transforms_weight (hk : 0 < k) (step : k^2 ≤ σ) (hd : 0 < d)
    (stages : List (List I)) (number : stages.length * σ ≤ C*n)
    (factors : stages.flatten.length ≤ C*n*d) :
    (transformTests d σ stages).sum*k ≤ 24*C*n := by
  have hσ := Nat.lt_of_lt_of_le (Nat.pow_pos hk) step
  have z := transform_count hd hσ stages number factors
  rw [transformTests,List.sum_replicate_nat,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (transform_weight step))
  have h := Nat.mul_le_mul_left 12 z
  rw [show 24 = 12*2 by decide,Nat.mul_assoc 12 2,Nat.mul_assoc 12 (2*C),Nat.mul_assoc 2]
  refine Nat.le_trans (Nat.le_of_eq ?_) h
  rw [show 12 = 6*2 by decide]
  ac_rfl

theorem total (hk : 0 < k) (step : k^2 ≤ σ) (fit : σ ≤ n) (hd : 0 < d)
    (l : Nat) (stages : List (List I)) (number : stages.length * σ ≤ C*n)
    (factors : stages.flatten.length ≤ C*n*d) :
    (tests n l σ k d stages).sum * k ≤ (408+24*C)*n := by
  have a := block_weight hk step fit l
  have b := window_weight hk step fit l
  have c := transforms_weight hk step hd stages number factors
  rw [tests,List.sum_append,List.sum_append,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

end ThinMatmul.BlockVariance
