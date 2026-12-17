import GroupRefreshWindow

/-! Conditioning on the histories strictly before and strictly after
an interval costs no probability in a uniform bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1190000
noncomputable section
namespace ThinMatmul.Border.Refresh
open Real
variable {z : Fin 3 → ℝ} {ts us : List ℝ} {C : ℝ} {r J ℓ a b : ℕ}

theorem expect_middle (hz : Valid z) (ha : ts.length=a) (hb : us.length=b)
    (vs : List ℝ) (o : Fin 3) (F : Fin 3 → Path → ℝ) :
    expect z (ts++(us++vs)) (fun w => F (lastMark o (w.take a)) ((w.drop a).take b)) =
      expect z ts (fun w => expect z us (F (lastMark o w))) := by
  rw [expect_append]
  apply expect_eq
  intro w len
  rw [expect_append]
  apply expect_eq
  intro u len'
  have h := len.trans ha
  have k := len'.trans hb
  simp only [← h,← k,List.take_left,List.drop_left,expect_const hz]

def Within (z : Fin 3 → ℝ) (C : ℝ) (r ℓ s J : ℕ) (i : Fin 3)
    (ts : List ℝ) (o : Fin 3) (w : Path) : Prop :=
  (s+J)*r ≤ ts.length →
    Good z C ℓ J i ((ts.drop (s*r)).take (J*r))
      (lastMark o (w.take (s*r))) ((w.drop (s*r)).take (J*r))

theorem slice_failure (hz : Valid z) (hc : 4096 ≤ C) (hr : 2 ≤ r)
    (q : StepRange r ts) (ℓ s J : ℕ) (i o : Fin 3) :
    expect z ts (fun w => flag (¬Within z C r ℓ s J i ts o w)) ≤ 8*exp (-(48*(ℓ:ℝ))) := by
  by_cases fit : (s+J)*r ≤ ts.length
  · let a := ts.take (s*r)
    let u := (ts.drop (s*r)).take (J*r)
    let v := (ts.drop (s*r)).drop (J*r)
    have length := fit
    rw [Nat.add_mul] at length
    have ha : a.length=s*r := by simp [a,min_eq_left (by omega : s*r≤ts.length)]
    have hu : u.length=J*r := by simp [u,min_eq_left (by omega : J*r ≤ ts.length-s*r)]
    have eq : ts=a++(u++v) := by simp [a,u,v]
    have ra : Ready a := (show StepRange r a from fun _ h =>
      q _ (List.mem_of_mem_take h)).ready hr
    have ru : StepRange r u := fun _ h =>
      q _ (List.mem_of_mem_drop (List.mem_of_mem_take h))
    let F := fun j w => flag (¬Good z C ℓ J i u j w)
    simp only [Within,fit,true_implies]
    change expect z ts (fun w => F (lastMark o (w.take (s*r))) ((w.drop (s*r)).take (J*r))) ≤ _
    rw [eq,expect_middle hz ha hu v o F]
    exact (expect_mono hz ra (g:=fun _ => 8*exp (-(48*(ℓ:ℝ))))
      (fun w _ => window_failure hz hc hr ru hu ℓ i (lastMark o w))).trans_eq (expect_const hz a _)
  have no (w : Path) : Within z C r ℓ s J i ts o w := fun h => (fit h).elim
  simp only [flag_false (not_not.mpr (no _)),expect_const hz]
  positivity

end ThinMatmul.Border.Refresh
