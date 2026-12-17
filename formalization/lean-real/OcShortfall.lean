import OcRuns

/-! A one-sided second-moment bound for the number of long runs.
Work directly with disjoint pairs of consecutive unit blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ThinMatmul.Border.Occupancy

def loss (a : ℝ) := (max a 0)^2

theorem loss_nonneg (a : ℝ) : 0 ≤ loss a := sq_nonneg _
theorem loss_mono : Monotone loss := by
  intro a b h
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max h le_rfl) _

theorem loss_le (a : ℝ) : loss a ≤ a^2 := by
  unfold loss
  rw [max_def]
  split <;> nlinarith

theorem pair_loss (a : ℝ) :
    (3*loss (a+1/4)+loss (a-3/4))/4 ≤ loss a + 1 := by
  by_cases h : 0 ≤ a
  · have e : loss a = a^2 := by simp [loss,h]
    nlinarith [loss_le (a+1/4),loss_le (a-3/4)]
  · have l := loss_mono (show a+1/4 ≤ 1/4 by linarith)
    have r := loss_mono (show a-3/4 ≤ 1/4 by linarith)
    linarith [loss_le (1/4),loss_nonneg a]

def center (n : ℕ) := (↑(n/2:ℕ) : ℝ)/4

theorem center_step (n : ℕ) : center (n+1+1) = center n+1/4 := by
  unfold center
  rw [show (n+1+1)/2=n/2+1 by omega]
  push_cast
  ring

theorem shortfall (bs : List (List ℝ)) (hb : ∀ t ∈ bs, valid t) (a : ℝ) :
    cuts bs.flatten (fun w => loss (a + center bs.length - heavy (lengths bs.flatten w).2)) ≤
      loss a + bs.length := by
  match bs with
  | [] => simp [cuts,lengths,push,center]
  | [t] =>
    refine le_trans (cuts_mono (safe_flat hb) (G:=fun _ => loss a) ?_) ?_
    · intro w _
      apply loss_mono
      simp [center]
    · simp [cuts_const]
  | t::u::bs =>
    have ht := hb t (by simp)
    have hu := hb u (by simp)
    have rest : ∀ v ∈ bs, valid v := fun v hv => hb v (by simp [hv])
    let F := fun b c : Bool => loss (a+1/4-(if b && !c then 1 else 0)) + bs.length
    simp only [List.flatten_cons,List.length_cons,center_step,cuts_append]
    refine le_trans (cuts_mono ht.1 (G:=fun w => cuts u (fun v => F (w.any id) (v.any id))) ?_) ?_
    · intro w hw
      refine cuts_mono hu.1 ?_
      intro v hv
      refine le_trans (cuts_mono (safe_flat rest) ?_)
        (shortfall bs rest (a+1/4-(if w.any id && !(v.any id) then 1 else 0)))
      intro x hx
      rw [lengths_append hw,lengths_append hv]
      have h := pair_gain ht hu hw hv (lengths bs.flatten x) (lengths_pos (safe_flat rest) hx)
      apply loss_mono
      have h' := Nat.cast_le (α:=ℝ) |>.mpr h
      push_cast at h'
      linarith
    · simp only [cuts_block hu (F _)]
      rw [cuts_block ht (fun b => (F b false + F b true)/2)]
      simp only [F,Bool.not_true,Bool.not_false,Bool.false_and,Bool.true_and,Bool.false_eq_true,
        ite_false,ite_true,sub_zero,show a+1/4-1=a-3/4 by ring]
      push_cast
      linarith [pair_loss a]

theorem shortfall_zero (bs : List (List ℝ)) (hb : ∀ t ∈ bs, valid t) :
    cuts bs.flatten (fun w => loss (center bs.length - heavy (lengths bs.flatten w).2)) ≤
      bs.length := by
  have h := shortfall bs hb 0
  rw [show loss 0=0 by simp [loss]] at h
  simpa using h

end ThinMatmul.Border.Occupancy
end
