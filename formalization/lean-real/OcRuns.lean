import OcCuts

/-! Run lengths from adjacent blocks. A reset in the earlier block
followed by an uninterrupted later block guarantees one more heavy run. -/
set_option autoImplicit false
noncomputable section
namespace ThinMatmul.Border.Occupancy
variable {ts us : List ℝ} {w v : List Bool} {z : ℝ × List ℝ}

theorem duration_nonneg {t : ℝ} (ht : 0 < t ∧ 2*t ≤ 1) : 0 ≤ duration t :=
  div_nonneg (ht.1.le.trans (Tail.clock ht.1 ht.2).1) (Real.log_nonneg (by norm_num))

theorem safe_flat {bs : List (List ℝ)} (hb : ∀ t ∈ bs, valid t) :
    safe bs.flatten := by
  intro t ht
  obtain ⟨u,hu,v⟩ := List.mem_flatten.mp ht
  exact (hb u hu).1 t v

theorem push_pos (ht : safe ts) (hw : w.length=ts.length) (hz : 0 ≤ z.1) :
    0 ≤ (push ts w z).1 := by
  induction ts generalizing w with
  | nil => exact hz
  | cons t ts ih =>
    have pt := duration_nonneg (ht t (by simp))
    cases w with
    | nil => simp at hw
    | cons b w =>
      have p := ih (w:=w) (fun x hx => ht x (by simp [hx])) (by simpa using hw)
      cases b <;> simp [push] <;> linarith

theorem lengths_pos (ht : safe ts) (hw : w.length=ts.length) :
    0 ≤ (lengths ts w).1 := push_pos ht hw (le_refl _)

theorem push_idle (hw : w.length=ts.length) (idle : w.any id=false) (z : ℝ × List ℝ) :
    push ts w z = ((ts.map duration).sum + z.1,z.2) := by
  induction ts generalizing w with
  | nil => simp [push]
  | cons t ts ih =>
    cases w with
    | nil => simp at hw
    | cons b w =>
      simp at idle
      rw [idle.1]
      simp [push, ih (w:=w) (by simpa using hw) (by simpa using idle.2),add_assoc]

theorem push_keeps (ts : List ℝ) (w : List Bool) (z : ℝ × List ℝ) :
    heavy z.2 ≤ heavy (push ts w z).2 := by
  induction ts generalizing w with
  | nil => exact le_rfl
  | cons t ts ih =>
    cases w with
    | nil => exact le_rfl
    | cons b w =>
      cases b
      · exact ih w
      · exact (ih w).trans (by simp [push,heavy_cons])

theorem push_active (ht : safe ts) (hw : w.length=ts.length) (active : w.any id=true)
    (z : ℝ × List ℝ) : (push ts w z).1 ≤ (ts.map duration).sum ∧
      (1 ≤ z.1 → heavy z.2 + 1 ≤ heavy (push ts w z).2) := by
  induction ts generalizing w with
  | nil => simp_all
  | cons t ts ih =>
    have ok : safe ts := fun x hx => ht x (by simp [hx])
    have p : 0 ≤ (ts.map duration).sum :=
      List.sum_nonneg (by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
        exact duration_nonneg (ok x hx))
    cases w with
    | nil => simp at hw
    | cons b w =>
      have e : w.length=ts.length := by simpa using hw
      cases b
      · have h := ih ok e (by simpa using active)
        exact ⟨by simp [push,h.1],h.2⟩
      · refine ⟨by simpa [push] using p,fun h => ?_⟩
        simp only [push,ite_true,heavy_cons]
        cases eq : w.any id with
        | true => exact ((ih ok e eq).2 h).trans (by omega)
        | false =>
          rw [push_idle e eq]
          simp [show 1 ≤ (ts.map duration).sum+z.1 by linarith]

theorem pair_gain (ht : valid ts) (hu : valid us) (hw : w.length=ts.length)
    (hv : v.length=us.length) (z : ℝ × List ℝ) (hz : 0 ≤ z.1) :
    heavy z.2 + (if w.any id && !(v.any id) then 1 else 0) ≤
      heavy (push ts w (push us v z)).2 := by
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [push_idle hv h.2,hu.2.1]
    exact (push_active ht.1 hw h.1 (1+z.1,z.2)).2 (by change 1 ≤ 1+z.1;linarith)
  · rw [add_zero]
    exact (push_keeps us v z).trans (push_keeps ts w _)

theorem lead_exp {bs : List (List ℝ)} (hb : ∀ t ∈ bs, valid t) :
    cuts bs.flatten (fun w => (lengths bs.flatten w).1) ≤ 2 := by
  induction bs with
  | nil => norm_num [cuts,lengths,push]
  | cons t bs ih =>
    have h : valid t := hb t (by simp)
    have next : ∀ u ∈ bs, valid u := fun u hu => hb u (by simp [hu])
    rw [List.flatten_cons,cuts_append]
    let F := fun b : Bool => if b then (1:ℝ) else 3
    refine le_trans (cuts_mono h.1 (G:=fun w => F (w.any id)) ?_) ?_
    · intro w hw
      simp only [lengths_append hw]
      cases eq : w.any id with
      | true =>
        rw [show F true = 1 by rfl,←cuts_const bs.flatten 1]
        exact cuts_mono (safe_flat next) fun _ _ =>
          ((push_active h.1 hw eq _).1.trans h.2.1.le)
      | false =>
        simp only [push_idle hw eq,h.2.1,cuts_add,cuts_const]
        change 1+_ ≤ 3
        linarith [ih next]
    · rw [cuts_block h];norm_num [F]

end ThinMatmul.Border.Occupancy
end
