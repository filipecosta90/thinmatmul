import OcStart

/-! A heavy bit that leaves the sum in a unit interval can be charged
to a change of a monotone three-valued test. The correlation with
the sum of the heavy signs costs at most its standard deviation. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
noncomputable section
namespace ThinMatmul.Border.Occupancy
open Real
variable {ws : List ℝ} {F G : ℝ → ℝ} {w a b : ℝ}

@[simp] theorem heavy_nil : heavy [] = 0 := rfl
theorem heavy_cons (w : ℝ) (ws : List ℝ) :
    heavy (w::ws) = heavy ws + if 1 ≤ w then 1 else 0 := by
  by_cases h : 1 ≤ w <;> simp [heavy,h]

theorem fair_const (ws : List ℝ) (a : ℝ) : fair ws (fun _ => a) = a := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [fair,ih]; ring

theorem fair_add (ws : List ℝ) (F G : ℝ → ℝ) :
    fair ws (fun x => F x + G x) = fair ws F + fair ws G := by
  induction ws generalizing F G with
  | nil => rfl
  | cons w ws ih =>
    rw [fair,ih F G,ih (fun x => F (w+x)) (fun x => G (w+x)),fair,fair]
    ring

theorem fair_mono (ws : List ℝ) (h : ∀ x, F x ≤ G x) : fair ws F ≤ fair ws G := by
  induction ws generalizing F G with
  | nil => exact h _
  | cons w ws ih =>
    rw [fair,fair]
    exact div_le_div_of_nonneg_right (add_le_add (ih h) (ih fun _ => h _)) (by norm_num)

private def joint : List ℝ → (ℝ → ℝ → ℝ) → ℝ
  | [], F => F 0 0
  | w::ws, F =>
      let v : ℝ := if 1 ≤ w then 1 else 0
      (joint ws (fun x y => F x (y-v)) + joint ws (fun x y => F (w+x) (y+v)))/2

private theorem joint_add (ws : List ℝ) (F G : ℝ → ℝ → ℝ) :
    joint ws (fun x y => F x y + G x y) = joint ws F + joint ws G := by
  induction ws generalizing F G with
  | nil => rfl
  | cons w ws ih =>
    simp only [joint]
    rw [ih (fun x y => F x (y-_)) (fun x y => G x (y-_)),
      ih (fun x y => F (w+x) (y+_)) (fun x y => G (w+x) (y+_))]
    ring

private theorem joint_mul (ws : List ℝ) (a : ℝ) (F : ℝ → ℝ → ℝ) :
    joint ws (fun x y => a * F x y) = a * joint ws F := by
  induction ws generalizing F with
  | nil => rfl
  | cons w ws ih =>
    simp only [joint]
    rw [ih (fun x y => F x (y-_)),ih (fun x y => F (w+x) (y+_))]
    ring

private theorem joint_mono (ws : List ℝ) {F G : ℝ → ℝ → ℝ} (h : ∀ x y, F x y ≤ G x y) :
    joint ws F ≤ joint ws G := by
  induction ws generalizing F G with
  | nil => exact h _ _
  | cons w ws ih =>
    simp only [joint]
    exact div_le_div_of_nonneg_right
      (add_le_add (ih fun _ _ => h _ _) (ih fun _ _ => h _ _)) (by norm_num)

private theorem joint_fair (ws : List ℝ) (F : ℝ → ℝ) :
    joint ws (fun x _ => F x) = fair ws F := by
  induction ws generalizing F with
  | nil => rfl
  | cons w ws ih =>
    simp only [joint,fair]
    rw [ih F,ih (fun x => F (w+x))]

private theorem moment (ws : List ℝ) (a : ℝ) :
    joint ws (fun _ y => (a+y)^2) = a^2 + (heavy ws:ℝ) := by
  induction ws generalizing a with
  | nil => simp [joint]
  | cons w ws ih =>
    let v : ℝ := if 1 ≤ w then 1 else 0
    rw [joint,heavy_cons]
    change (joint ws (fun _ y => (a+(y-v))^2) + joint ws (fun _ y => (a+(y+v))^2))/2 = _
    simp only [show ∀ y : ℝ, a+(y-v)=a-v+y by intro;ring,
      show ∀ y : ℝ, a+(y+v)=a+v+y by intro;ring]
    rw [ih,ih]
    unfold v
    split <;> push_cast <;> ring

private def box (a x : ℝ) : ℝ := if a ≤ x ∧ x < a+1 then 1 else 0
private def sign (a x : ℝ) : ℝ := if x < a then -1 else if x < a+1 then 0 else 1

private theorem crossing (a h w x : ℝ) (hw : 1 ≤ w) :
    box a (h+x) + box a (h+w+x) ≤ sign a (h+w+x) - sign a (h+x) := by
  unfold box sign
  split_ifs <;> linarith

private theorem influence (ws : List ℝ) (a h : ℝ) :
    (heavy ws:ℝ) * fair ws (fun x => box a (h+x)) ≤
      joint ws (fun x y => y*sign a (h+x)) := by
  induction ws generalizing h with
  | nil => simp [fair,joint]
  | cons w ws ih =>
    have low := ih h
    have high := ih (h+w)
    rw [fair,joint,heavy_cons]
    simp only [←add_assoc h w]
    by_cases hw : 1 ≤ w
    · have pay := fair_mono ws (fun x => crossing a h w x hw)
      rw [fair_add] at pay
      have p := fair_add ws (fun x => sign a (h+w+x)-sign a (h+x)) (fun x => sign a (h+x))
      simp only [sub_add_cancel] at p
      simp only [ite_eq_left hw,sub_eq_add_neg,add_mul,one_mul,neg_mul]
      rw [joint_add ws (fun x y => y*sign a (h+x)) (fun x _ => -(sign a (h+x))),
        joint_add ws (fun x y => y*sign a (h+w+x)) (fun x _ => sign a (h+w+x)),
        joint_fair,joint_fair]
      have z := fair_add ws (fun x => -(sign a (h+x))) (fun x => sign a (h+x))
      simp only [neg_add_cancel,fair_const] at z
      push_cast
      linarith only [low,high,pay,p,z]
    · simp only [ite_eq_right hw,sub_zero,add_zero]
      linarith only [low,high]

private theorem bounded (ws : List ℝ) (a : ℝ) :
    joint ws (fun x y => y * sign a x) ≤ Real.sqrt (heavy ws) := by
  let k : ℝ := heavy ws
  let c := Real.sqrt k
  have sq : c^2=k := Real.sq_sqrt (Nat.cast_nonneg _)
  have z (x y : ℝ) : 2*c * (y*sign a x) ≤ y^2 + c^2 := by
    unfold sign
    split_ifs <;> nlinarith [sq_nonneg (y-c),sq_nonneg (y+c)]
  have r := joint_mono ws z
  rw [joint_mul ws (2*c) (fun x y => y*sign a x),
    joint_add ws (fun _ y => y^2) (fun _ _ => c^2),
    joint_fair ws (fun _ => c^2),fair_const] at r
  have m := moment ws 0
  norm_num at m
  rw [m] at r
  by_cases h : 0 < k
  · have pos : 0 < c := Real.sqrt_pos.mpr h
    apply le_of_mul_le_mul_left _ (show 0<2*c by positivity)
    exact r.trans (by change k+c^2 ≤ 2*c*c;linarith)
  · have h₀ : k = 0 := le_antisymm (le_of_not_gt h) (Nat.cast_nonneg _)
    have z' (x y : ℝ) (b : ℝ) : 2*b * (y*sign a x) ≤ y^2 + b^2 := by
      unfold sign
      split_ifs <;> nlinarith [sq_nonneg (y-b),sq_nonneg (y+b)]
    let b := joint ws (fun x y => y * sign a x)
    have q := joint_mono ws (fun x y => z' x y b)
    rw [joint_mul ws (2*b) (fun x y => y*sign a x),
      joint_add ws (fun _ y => y^2) (fun _ _ => b^2),
      joint_fair ws (fun _ => b^2),fair_const,m] at q
    change 2*b*b ≤ k+b^2 at q
    exact le_trans (show b ≤ 0 by nlinarith) (Real.sqrt_nonneg _)

theorem unit_interval (ws : List ℝ) (a : ℝ) {k : ℕ} (hk : 0<k) (many : k ≤ heavy ws) :
    fair ws (fun x => if a ≤ x ∧ x < a+1 then 1 else 0) ≤ 1/Real.sqrt k := by
  have mass := influence ws a 0
  simp only [zero_add] at mass
  have y := mass.trans (bounded ws a)
  have p : 0 < heavy ws := hk.trans_le many
  have h := Real.sqrt_pos.mpr (Nat.cast_pos.mpr p)
  have bk := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  suffices v : fair ws (fun x => box a x) ≤ 1/Real.sqrt (heavy ws) from
    v.trans (one_div_le_one_div_of_le bk (Real.sqrt_le_sqrt (Nat.cast_le.mpr many)))
  rw [le_div_iff₀ h]
  apply le_of_mul_le_mul_right _ h
  rw [mul_assoc,←pow_two,Real.sq_sqrt (Nat.cast_nonneg _),one_mul,mul_comm]
  exact y

end ThinMatmul.Border.Occupancy
end
