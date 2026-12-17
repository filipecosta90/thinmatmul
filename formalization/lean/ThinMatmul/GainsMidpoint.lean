import ThinMatmul.GainsBounds

/-!
Finite midpoint estimate for Lemma E.1. Subdivide [0,t] into
increments of size at most t², apply the logarithm tangent inequality
in both directions on each interval and telescope the quadratic
polynomial x+x²/2. For t=1/u, take u equal increments t².
-/
namespace ThinMatmul.Gains
open Lean.Grind OrderedRing
universe v
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {t h x : K}

def Fine (t : K) := ∃ l : List K, l.sum = t ∧ ∀ h ∈ l, 0 ≤ h ∧ h ≤ t^2

theorem fine_reciprocal (n : Nat) (ht : (List.replicate n t).sum = 1) : Fine t := by
  refine ⟨List.replicate n (t^2),?_,?_⟩
  · have e (m : Nat) : (List.replicate m (t^2)).sum = t*(List.replicate m t).sum := by
      induction m with
      | zero => simp; grind
      | succ m ih =>
        rw [List.replicate_succ, List.sum_cons, ih, List.replicate_succ, List.sum_cons]
        grind
    rw [e,ht]
    grind
  · intro h hh
    have := (List.mem_replicate.mp hh).2
    subst h
    exact ⟨sq_nonneg,by grind⟩

def approx (x : K) := x+x^2/2

theorem tangent (L : Log K) (_hx : 0 ≤ x) (hh : 0 ≤ h) (he : x+h < 1) :
    h/(1-x) ≤ step L (x+h)-step L x ∧
    step L (x+h)-step L x ≤ h/(1-(x+h)) := by
  have ha : 0 < 1-x := by grind
  have hb : 0 < 1-(x+h) := by grind
  have lo := L.upper _ (div_pos hb ha)
  have hi := L.upper _ (div_pos ha hb)
  rw [L.quotient _ _ hb ha, show (1-(x+h))/(1-x)-1 = -(h/(1-x)) by grind] at lo
  rw [L.quotient _ _ ha hb, show (1-x)/(1-(x+h))-1 = h/(1-(x+h)) by grind] at hi
  unfold step
  grind

theorem reciprocal_bounds (_hx : 0 ≤ x) (hx' : 2*x ≤ 1) :
    1+x ≤ 1/(1-x) ∧ 1/(1-x) ≤ 1+x+2*x^2 := by
  have h : 0 < 1-x := by grind
  have q : 0 ≤ x^2 := sq_nonneg
  have r := mul_nonneg q (show 0 ≤ 1-2*x by grind)
  constructor
  · apply cancel_le h
    rw [Field.div_mul_cancel (by grind), show (1+x)*(1-x) = 1-x^2 by grind]
    grind
  · apply div_le h
    rw [show (1+x+2*x^2)*(1-x) = 1+x^2*(1-2*x) by grind]
    grind

theorem local_error (L : Log K) (ht' : 2*t ≤ 1) (hx : 0 ≤ x)
    (hh : 0 ≤ h) (hh' : h ≤ t^2) (he : x+h ≤ t) :
    Within (h*(3*t^2)) ((step L (x+h)-approx (x+h))-(step L x-approx x)) := by
  obtain ⟨lo,hi⟩ := tangent L hx hh (by grind)
  have ls := mul_le_mul_of_nonneg_left (reciprocal_bounds hx (by grind)).1 hh
  have rs := mul_le_mul_of_nonneg_left (reciprocal_bounds (x:=x+h) (by grind) (by grind)).2 hh
  rw [show h*(1/(1-x)) = h/(1-x) by grind] at ls
  rw [show h*(1/(1-(x+h))) = h/(1-(x+h)) by grind] at rs
  have square : (x+h)^2 ≤ t^2 := by
    have m := mul_nonneg (show 0 ≤ t-(x+h) by grind) (show 0 ≤ t+(x+h) by grind)
    rw [show (t-(x+h))*(t+(x+h)) = t^2-(x+h)^2 by grind] at m
    grind
  have e₁ : 1+x+h/2-3*t^2 ≤ 1+x := by grind
  have e₂ : 1+(x+h)+2*(x+h)^2 ≤ 1+x+h/2+3*t^2 := by grind
  have a := Std.le_trans (mul_le_mul_of_nonneg_left e₁ hh) (Std.le_trans ls lo)
  have b := Std.le_trans (Std.le_trans hi rs) (mul_le_mul_of_nonneg_left e₂ hh)
  rw [show h*(1+x+h/2-3*t^2) = approx (x+h)-approx x-h*(3*t^2) by unfold approx; grind] at a
  rw [show h*(1+x+h/2+3*t^2) = approx (x+h)-approx x+h*(3*t^2) by unfold approx; grind] at b
  unfold Within
  grind

theorem step_approx (L : Log K) (ht' : 2*t ≤ 1) (hf : Fine t) :
    Within (3*t^3) (step L t-approx t) := by
  have e (l : List K) (hl : ∀ h ∈ l, 0 ≤ h ∧ h ≤ t^2) (he : l.sum ≤ t) :
      0 ≤ l.sum ∧ Within (l.sum*(3*t^2)) (step L l.sum-approx l.sum) := by
    induction l with
    | nil =>
      have z : step L 0 = 0 := by
        rw [step, show (1:K)-0 = 1 by grind, L.one]
        grind
      simp only [List.sum_nil, z, approx, Within]
      grind
    | cons h l ih =>
      rw [List.sum_cons] at he ⊢
      obtain ⟨hh,hh'⟩ := hl h (by simp)
      obtain ⟨hx,ih'⟩ := ih (fun i hi => hl i (by simp [hi])) (by grind)
      have m := (local_error L ht' hx hh hh' (by grind)).add ih'
      rw [show h*(3*t^2)+l.sum*(3*t^2) = (h+l.sum)*(3*t^2) by grind,
        show l.sum+h = h+l.sum by grind, AddCommGroup.sub_add_cancel] at m
      exact ⟨by grind,m⟩
  obtain ⟨l,h,hl⟩ := hf
  have r := (e l hl (by grind)).2
  rwa [h, show t*(3*t^2) = 3*t^3 by grind] at r

/-- S=W+O(t³), with an explicit constant independent of the schedule. -/
theorem midpoint_error (L : Log K) (ht : 0 < t) (ht' : 2*t ≤ 1) (hf : Fine t) :
    Within (4*t^3) (step L t-W t) := by
  have w := (W_spec ht ht').1
  have e : W t-approx t = (t^3/4)/(1-t/2) := by
    have : 0 < 1-t/2 := by grind
    unfold approx
    grind
  have q := cubic_nonneg (show 0 ≤ t by grind)
  have lo : 0 ≤ (t^3/4)/(1-t/2) := by
    have pos : 0 < t^3 := by
      rw [show t^3 = t*t*t by grind]
      exact mul_pos (mul_pos ht ht) ht
    have := div_pos (div_pos pos (show (0:K) < 4 by grind)) (show 0 < 1-t/2 by grind)
    grind
  have hi : (t^3/4)/(1-t/2) ≤ t^3 := by
    have m := mul_le_mul_of_nonneg_left (show 1/4 ≤ 1-t/2 by grind) q
    rw [show t^3*(1/4) = t^3/4 by grind] at m
    exact div_le (by grind) m
  have m := step_approx L ht' hf
  unfold Within at *
  grind

end ThinMatmul.Gains
