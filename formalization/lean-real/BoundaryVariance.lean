import BoundaryCoins

/-! The second moment about any center, with no assumption of
independence between gains on successive moves. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
namespace ThinMatmul.Border.Tail
open Real
noncomputable section
variable {l : List Move} {F G : Test}
variable {f x y t b m : ℝ}

theorem dispersion {p u v c d M : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (gap : |u-v| ≤ 8) :
    (1-p)*(64*M + (u-(c-d))^2) + p*(64*M+(v-(c-d))^2) ≤
      64*(p+M)+(d+(1-p)*u+p*v-c)^2 := by
  have h : (u-v)^2 ≤ 64 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (u-v)]
  have w := mul_le_mul_of_nonneg_left h (mul_nonneg hp (sub_nonneg.mpr hq))
  linarith [sq_nonneg p]

theorem variance (ok : ∀ a ∈ l, Good f a) (i z : Mark) (c : ℝ) :
    run f l (fun w => (score i l z w - c)^2) ≤ 64*mass f l+(mean f i l z-c)^2 := by
  induction l generalizing z c with
  | nil => simp [run,score,mass,mean]
  | cons a l ih =>
    simp only [List.forall_mem_cons] at ok
    have eq (b : Bool) (w : List Bool) :
        score i (a::l) z (b::w)-c =
          score i l (if b then a.aim else z) w - (c-a.credit i z) := by rw [score];ring
    have id : mass f (a::l) = a.chance f + mass f l := by simp [mass]
    rw [run,id,mean]
    simp only [eq, Bool.false_eq_true,ite_false,ite_true]
    exact le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (ih ok.2 z _) (sub_nonneg.mpr ok.1.2.1.le))
      (mul_le_mul_of_nonneg_left (ih ok.2 a.aim _) ok.1.1.le))
      (dispersion ok.1.1.le ok.1.2.1.le (spread ok.2 i z a.aim))

open scoped Classical in
def hit (good : List Bool → Prop) : Test := fun w => if good w then 1 else 0

end
end ThinMatmul.Border.Tail
