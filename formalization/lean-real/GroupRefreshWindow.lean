import GroupRefreshTail

/-! Uniform bounds on the gain and the number of exchanges for any
one interval of consecutive tosses, without conditioning on its entrance. -/
set_option autoImplicit false
set_option maxHeartbeats 1240000
noncomputable section
namespace ThinMatmul.Border.Refresh
open Real
variable {z : Fin 3 → ℝ} {ts : List ℝ} {C : ℝ} {r J ℓ : ℕ}

def StepRange (r : ℕ) (ts : List ℝ) :=
  ∀ t ∈ ts, 1/(2*(r:ℝ)) ≤ t ∧ t ≤ 1/(r:ℝ)

theorem StepRange.ready (hr : 2 ≤ r) (q : StepRange r ts) : Ready ts := by
  intro t h
  obtain ⟨a,b⟩ := q t h
  exact ⟨(by positivity : 0≤1/(2*(r:ℝ))).trans a,
    b.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr))⟩

theorem StepRange.elapsed (hr : 2 ≤ r) (q : StepRange r ts) (len : ts.length=J*r) :
    (J:ℝ)/2 ≤ ts.sum ∧ ts.sum ≤ J := by
  have h : (ts.length:ℝ)/(2*r) ≤ ts.sum ∧ ts.sum ≤ (ts.length:ℝ)/r := by
    clear len
    induction ts with
    | nil => simp
    | cons t ts ih =>
      obtain ⟨a,b⟩ := q t List.mem_cons_self
      obtain ⟨l,u⟩ := ih (fun x hx => q x (List.mem_cons_of_mem _ hx))
      rw [List.length_cons,List.sum_cons]
      push_cast
      rw [add_div,add_div]
      constructor <;> linarith
  have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  rw [len] at h
  push_cast at h
  rw [show (J:ℝ)*r/(2*r)=J/2 by field_simp, mul_div_cancel_right₀ _ rp.ne'] at h
  exact h

theorem nonneg_pair (ht : Ready ts) (i o : Fin 3) (w : Path) :
    0 ≤ rewards i ts o w ∧ 0 ≤ swaps i ts o w := by
  induction ts generalizing o w with
  | nil => simp [tally,rewards,swaps]
  | cons t ts ih =>
    cases w with
    | nil => simp [tally,rewards,swaps]
    | cons h w =>
      obtain ⟨j,b⟩ := h
      obtain ⟨h,k⟩ := ih ht.tail (if b then j else o) w
      have e := ht.head.1.trans (half_step ht.head.1 ht.head.2).1
      constructor
      · refine add_nonneg (show 0 ≤ award o j i t b from ?_) h
        unfold award
        split_ifs <;> first | exact le_rfl | exact mul_nonneg (by norm_num) e
      refine add_nonneg (show 0 ≤ change o j i b from ?_) k
      unfold change
      split <;> norm_num

structure Good (z : Fin 3 → ℝ) (C : ℝ) (ℓ J : ℕ) (i : Fin 3)
    (ts : List ℝ) (o : Fin 3) (w : Path) : Prop where
  lo : targetGain z i*J/C - C*ℓ ≤ rewards i ts o w
  hi : rewards i ts o w ≤ C*(targetGain z i*J+ℓ)
  count : swaps i ts o w ≤ C*(targetGain z i*J+ℓ)

def exceeds (z : Fin 3 → ℝ) (C : ℝ) (ℓ J : ℕ) (i : Fin 3)
    (ts : List ℝ) (o : Fin 3) (w : Path) :=
  C*(targetGain z i*J+ℓ) < rewards i ts o w + swaps i ts o w

def misses (z : Fin 3 → ℝ) (C : ℝ) (ℓ J : ℕ) (i : Fin 3)
    (ts : List ℝ) (o : Fin 3) (w : Path) :=
  rewards i ts o w < targetGain z i*J/C - C*ℓ

theorem window_failure (hz : Valid z) (hc : 4096 ≤ C) (hr : 2 ≤ r)
    (q : StepRange r ts) (len : ts.length=J*r) (ℓ : ℕ) (i o : Fin 3) :
    expect z ts (fun w => flag (¬Good z C ℓ J i ts o w)) ≤ 8*exp (-(48*(ℓ:ℝ))) := by
  have ht := q.ready hr
  have elapsed := q.elapsed hr len
  have gn := gain_nn hz i
  have g := mul_nonneg gn (Nat.cast_nonneg (α:=ℝ) J)
  have e := Nat.cast_nonneg (α:=ℝ) ℓ
  have h := (positive_tilt hz i).tail hz ht o (48*(ℓ:ℝ))
    (exceeds z C ℓ J i ts o) (by
      intro w _ u
      unfold exceeds at u
      rw [tally_high,rate]
      linarith only [u,mul_le_mul_of_nonneg_left elapsed.2 gn,
        mul_le_mul_of_nonneg_right hc (add_nonneg g e),g,e])
  have k := (negative_tilt hz i).tail hz ht o (48*(ℓ:ℝ))
    (misses z C ℓ J i ts o) (by
      intro w _ u
      unfold misses at u
      rw [tally_low,rate]
      have b := div_le_div_of_nonneg_left g (by norm_num : (0:ℝ)<4096) hc
      linarith only [u,mul_le_mul_of_nonneg_left elapsed.1 gn,
        mul_le_mul_of_nonneg_right hc e,b,g,e])
  have v := add_le_add h k
  rw [← expect_add] at v
  refine (expect_mono hz ht ?_).trans (v.trans_eq (by ring))
  intro w _
  by_cases a : exceeds z C ℓ J i ts o w
  · rw [flag_true a]
    exact le_add_of_le_of_nonneg (by unfold flag;split <;> norm_num) (flag_nn _)
  by_cases b : misses z C ℓ J i ts o w
  · rw [flag_true b]
    exact le_add_of_nonneg_of_le (flag_nn _) (by unfold flag;split <;> norm_num)
  obtain ⟨m,n⟩ := nonneg_pair ht i o w
  have good : Good z C ℓ J i ts o w := by
    unfold exceeds at a
    exact ⟨le_of_not_gt b,by linarith,by linarith⟩
  rw [flag_false (not_not.mpr good)]
  exact add_nonneg (flag_nn _) (flag_nn _)
end ThinMatmul.Border.Refresh
