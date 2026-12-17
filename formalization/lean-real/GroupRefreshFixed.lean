import GroupRefresh
import RefreshLaw

/-! Remove randomness of the target sequence by selecting a mark, then
averaging the two possible continuations with that mark fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
noncomputable section
namespace ThinMatmul.Border.Refresh

theorem rewards_zip (i o : Fin 3) (ts : List ℝ) (ys : List (Fin 3)) (w : List Bool) :
    rewards i ts o (ys.zip w) = score i o (ts.zip ys) w := by
  induction ts generalizing o ys w with
  | nil => simp [rewards,tally,score]
  | cons t ts ih =>
    cases ys with
    | nil => simp [rewards,tally,score]
    | cons j ys =>
      cases w with
      | nil => simp [rewards,tally,score]
      | cons b w =>
        change award o j i t b + rewards i ts (if b then j else o) (ys.zip w) = _
        rw [ih,List.zip_cons_cons,score]
        simp [award,edge]
        split_ifs <;> grind

theorem swaps_zip (i o : Fin 3) (ts : List ℝ) (ys : List (Fin 3)) (w : List Bool) :
    swaps i ts o (ys.zip w) = exchanges i o (ts.zip ys) w := by
  induction ts generalizing o ys w with
  | nil => simp [swaps,tally,exchanges]
  | cons t ts ih =>
    cases ys with
    | nil => simp [swaps,tally,exchanges]
    | cons j ys =>
      cases w with
      | nil => simp [swaps,tally,exchanges]
      | cons b w =>
        change change o j i b + swaps i ts (if b then j else o) (ys.zip w) = _
        rw [ih,List.zip_cons_cons,exchanges]
        simp [change,edge]
        split_ifs <;> grind

theorem lastMark_zip (o : Fin 3) (ts : List ℝ) (ys : List (Fin 3)) (w : List Bool)
    (len : ys.length=ts.length) : lastMark o (ys.zip w) = output o (ts.zip ys) w := by
  induction ts generalizing o ys w with
  | nil => simp at len;subst ys;simp [lastMark,output]
  | cons t ts ih =>
    cases ys with
    | nil => simp at len
    | cons j ys =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      cases w with
      | nil => simp [lastMark,output]
      | cons b w => exact ih _ _ _ len

theorem fixed_scale_add (ts : List (ℝ × Fin 3)) (a b : ℝ) (f g : List Bool → ℝ) :
    fixed ts (fun w => a*f w+b*g w) = a*fixed ts f+b*fixed ts g := by
  induction ts generalizing f g with
  | nil => rfl
  | cons h ts ih =>
    rw [fixed,fixed,fixed]
    rw [ih (fun w => f (false::w)) (fun w => g (false::w)),
      ih (fun w => f (true::w)) (fun w => g (true::w))]
    ring

theorem maximize {z : Fin 3 → ℝ} (hz : Valid z) (f : Fin 3 → ℝ) :
    ∃ j, (∑ i, z i*f i) ≤ f j := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨j,(Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hj i hi) (hz.1 i))).trans_eq ?_⟩
  rw [← Finset.sum_mul,hz.2,one_mul]

theorem expect_schedule {z : Fin 3 → ℝ} (hz : Valid z) (ts : List ℝ) (f : Path → ℝ) :
    ∃ ys : List (Fin 3), ys.length=ts.length ∧
      expect z ts f ≤ fixed (ts.zip ys) (fun w => f (ys.zip w)) := by
  induction ts generalizing f with
  | nil => exact ⟨[],rfl,le_rfl⟩
  | cons t ts ih =>
    let g (j : Fin 3) (b : Bool) := fun w => f ((j,b)::w)
    obtain ⟨j,hj⟩ := maximize hz (fun j => (1-t)*expect z ts (g j false)+t*expect z ts (g j true))
    obtain ⟨ys,len,h⟩ := ih (fun w => (1-t)*g j false w+t*g j true w)
    rw [expect_add,expect_mul,expect_mul,
      fixed_scale_add _ _ _ (fun w => g j false (ys.zip w)) (fun w => g j true (ys.zip w))] at h
    exact ⟨j::ys,congrArg Nat.succ len,hj.trans h⟩

theorem expect_start {z : Fin 3 → ℝ} (hz : Valid z) (ts : List ℝ) (f : Fin 3 → Path → ℝ) :
    ∃ (o : Fin 3) (ys : List (Fin 3)), ys.length=ts.length ∧
      (∑ j, z j*expect z ts (f j)) ≤ fixed (ts.zip ys) (fun w => f o (ys.zip w)) := by
  obtain ⟨j,h⟩ := maximize hz (fun o => expect z ts (f o))
  obtain ⟨ys,len,q⟩ := expect_schedule hz ts (f j)
  exact ⟨j,ys,len,h.trans q⟩

end ThinMatmul.Border.Refresh
