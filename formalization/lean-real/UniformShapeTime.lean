import FieldSpace
import MeshResult

/-! Round the outer dimensions up and use the exact logarithm of the
inner dimension. The same clock and exponent error work on the entire
closed range from one column to the threshold. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5300
namespace ThinMatmul.Aspect.Mesh.Transition
open Real Filter WordRAM Straight
variable {A B x q ε : ℝ} {e : ℕ}

theorem middle (he : 0<e) (hx : 0<x) :
    side (logb 2 e / x * x) = e := by
  rw [side,div_mul_cancel₀ _ hx.ne',Real.rpow_logb (by norm_num) (by norm_num)
    (Nat.cast_pos.mpr he),Nat.ceil_natCast]

theorem inner (_ha : 0<A) (_hb : 0<B) (ab : A+B = 2)
    (hx : 0<x) (hp : 0≤ε) (he : 0<e) (fit : (e:ℝ) ≤ 2^((A*B/2-ε)*x)) :
    0 ≤ logb 2 e/x ∧ logb 2 e/x ≤ Shape.threshold A B := by
  have he' : (1:ℝ) ≤ e := by exact_mod_cast he
  refine ⟨div_nonneg (Real.logb_nonneg (by norm_num) he') hx.le,?_⟩
  rw [Shape.threshold,ab,div_le_iff₀ hx]
  exact (Real.logb_le_iff_le_rpow (by norm_num) (by linarith : 0<(e:ℝ))).mpr
    (fit.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (sub_le_self _ hp) hx.le)))

theorem fits (ha : 0<A) (hb : 0<B) (ab : A+B = 2)
    (hx : 0<x) (hp : 0≤ε) (he : 0<e) (fit : (e:ℝ) ≤ 2^((A*B/2-ε)*x)) :
    e ≤ side (A*x) ∧ e ≤ side (B*x) := by
  have t := (inner ha hb ab hx hp he fit).2
  obtain ⟨_,a,b⟩ := Shape.threshold_bounds ha hb
  have left := side_mono (mul_le_mul_of_nonneg_right (t.trans a.le) hx.le)
  have right := side_mono (mul_le_mul_of_nonneg_right (t.trans b.le) hx.le)
  rw [middle he hx] at left right
  exact ⟨left,right⟩

theorem through (ha : 0<A) (hb : 0<B) (hq : 0≤q) (lo : q ≤ Shape.threshold A B) :
    exponent A B q = A+B := by
  by_cases h : q = 0
  · rw [h,Aspect.zero]
  rw [exponent,ite_eq_right h,Shape.omega_through_threshold ha hb hq lo]

theorem arrange (ha : 0<A) (hb : 0<B) (ab : A+B = 2)
    (hq : 0≤q) (lo : q ≤ Shape.threshold A B) :
    ∃ s : Size, [A,q,B].Perm [s.a,s.b,s.c] ∧ s.a+s.b = 2 ∧ s.x = 2 := by
  obtain ⟨_,a,b⟩ := Shape.threshold_bounds ha hb
  rcases le_total B A with ba|ba
  · exact ⟨⟨A,B,q,hq,lo.trans b.le,ba⟩,List.Perm.cons A (.swap _ _ []),ab,
      (through ha hb hq lo).trans ab⟩
  have lb : q ≤ Shape.threshold B A := by
    simpa only [Shape.threshold,mul_comm B A,add_comm B A] using lo
  have s : B + A = 2 := (add_comm ..).trans ab
  exact ⟨⟨B,A,q,hq,lo.trans a.le,ba⟩,(List.Perm.cons A (.swap _ _ [])).trans
    (.swap _ _ _),s,(through hb ha hq lb).trans s⟩

theorem time (P : ParserCharge) (T : Tariff) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ x : ℝ in atTop, ∀ A B ε : ℝ, 0<A → 0<B → A+B=2 →
      0<ε → ε≤A*B/2 → ∀ e : ℕ, 0<e → (e:ℝ) ≤ 2^((A*B/2-ε)*x) →
      Paid P T A (logb 2 e/x) B x (2+M*(logb 2 x/x)^(2/5:ℝ)) := by
  obtain ⟨M,hm,h⟩ := Mesh.time P T (by norm_num : (1:ℝ)≤2)
  refine ⟨M,hm,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with x paid hx
  intro A B ε ha hb ab hp _ e he fit
  obtain ⟨hq,lo⟩ := inner ha hb ab hx hp.le he fit
  obtain ⟨s,perm,ar,size⟩ := arrange ha hb ab hq lo
  have g := paid s ar.le _ _ _ perm
  rw [size] at g
  exact g

end ThinMatmul.Aspect.Mesh.Transition
