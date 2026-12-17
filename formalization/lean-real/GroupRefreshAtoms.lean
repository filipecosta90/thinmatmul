import BorderPairRates

/-! Exact gain on the two branches of a paired step. The payment
from the first ordinary outcome belongs to the old side. When its
coin succeeds the side is refreshed by the second step instead. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ThinMatmul.Border.Paired
open Real
open Tail (Mark)
variable {t : ℝ}

theorem first_factor (ht : 0<t) (hu : 2*t≤1) :
    (1+Gains.A t (1/2))/(1-Gains.A t (1/2)) = (1-t)⁻¹ := by
  rw [(Tail.reference _).1,Gains.A₀]
  have p : 0<2-t := by linarith
  have q : 0<1-t := by linarith
  have a : 0<1-t/(2-t) := sub_pos.mpr ((div_lt_one p).mpr (by linarith))
  rw [div_eq_iff a.ne']
  field_simp
  ring

theorem pay_first (ht : 0<t) (hu : 2*t≤1) (i : Fin 3) (x : Mark) (b : Bool) :
    pay i x (Tail.first t) b =
      if Dyad.mark (Global.aim x) 0 i then
        if b then 0 else Tail.time t / log 2 else 0 := by
  simp only [pay,Tail.first,Global.aim,ite_true,first_factor ht hu,logb,log_inv]
  rfl

theorem pay_last (j : Bool) (i : Fin 3) (x : Mark) (b : Bool) :
    pay i x (Tail.last j t) b =
      if Dyad.mark (Global.aim x) (Global.aim (some j)) i then Tail.time t/log 2 else 0 := by
  simp only [pay,Tail.last,reduceCtorEq,ite_false,(Tail.reference _).2,Gains.B₀,
    show 2*(t/2)=t by ring,logb,← neg_div]
  rfl

theorem paired_award (ht : 0<t) (hu : 2*t≤1) (j a b : Bool) (i x : Mark) :
    let u := if a then none else x
    pay (Global.rewardLeg i) x (Tail.first t) a +
      pay (Global.rewardLeg i) u (Tail.last j t) b =
      Tail.reward j t i u / log 2 := by
  intro u
  rw [pay_first ht hu,pay_last]
  rcases i with _|(_|_) <;> rcases x with _|(_|_) <;> cases a <;> cases j <;>
    norm_num [u,Dyad.mark,Global.aim,Global.rewardLeg,Tail.reward]

theorem paired_limit (ht : 0<t) (hu : 2*t≤1) (j : Bool) (i x : Mark) :
    0 ≤ Tail.reward j t i x / log 2 ∧ Tail.reward j t i x/log 2 ≤ 4*t := by
  have p : 1/2 ≤ log 2 := by
    have e := log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ)⁻¹)
    rw [log_inv] at e
    linarith
  have h : 0<log 2 := by linarith
  have a := Tail.clock ht hu
  have lo := (ht.trans_le a.1).le
  have hi : Tail.time t/log 2 ≤ 4*t := (div_le_iff₀ h).mpr (by nlinarith [a.2.2])
  have upper : Tail.reward j t i x = 0 ∨ Tail.reward j t i x=Tail.time t := by
    cases i <;> simp only [Tail.reward] <;> split_ifs <;> simp
  rcases upper with e|e
  · rw [e,zero_div]
    exact ⟨le_rfl,by positivity⟩
  rw [e]
  exact ⟨div_nonneg lo h.le,hi⟩

end ThinMatmul.Border.Paired
