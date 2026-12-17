import OcMultiBounds
import TossDrift

/-! Lower tail for occupation with a fresh initial state at each root. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ThinMatmul.Border.Occupancy
open Real
open Tail.Toss (times)
variable {ts : List ℝ} {a t h : ℝ}

/-- Expected remaining duration before the first reset, including the
step on which it occurs. This is also the expected signed deficit
(duration minus twice the occupation) when starting at X. -/
def delay : List ℝ → ℝ
  | [] => 0
  | t :: ts => duration t + (1-t)*delay ts

private theorem delay_bounds (ok : safe ts) : 0 ≤ delay ts ∧ delay ts ≤ 4 := by
  induction ts with
  | nil => simp [delay]
  | cons t ts ih =>
    obtain ⟨p,q⟩ := ok t List.mem_cons_self
    have v : Tail.Toss.Legal 0 t := ⟨le_rfl,zero_le_one,p,q⟩
    have z : 0 ≤ 1-t := by linarith
    obtain ⟨lo,hi⟩ := ih fun x h => ok x (List.mem_cons_of_mem _ h)
    rw [delay]
    exact ⟨add_nonneg (p.le.trans v.duration_bounds.1) (mul_nonneg z lo),
      by linarith [mul_le_mul_of_nonneg_left hi z,v.duration_bounds.2.1]⟩

/-- With probability t/2 the next sign flips. Subtracting its conditional
mean leaves a centered increment with second moment (2t-t²)(ah)². -/
private theorem flip_exp (r : ℝ) (pt : 0 < t) (ct : 2*t ≤ 1)
    (ha : |a| ≤ 1/8) (hh : 0 ≤ h ∧ h ≤ 4) :
    (1-t/2)*exp (r+a*h) + t/2*exp (r-a*h) ≤
      exp (r+a*(1-t)*h+32*a^2*duration t) := by
  let g := a*h
  let c := r+a*(1-t)*h
  have hg : |g| ≤ 1/2 := by
    rw [show g=a*h from rfl,abs_mul,abs_of_nonneg hh.1]
    exact (mul_le_mul ha hh.2 hh.1 (by norm_num)).trans (by norm_num)
  have quad (u : ℝ) (hu : |u| ≤ 2) : exp (g*u) ≤ 1+g*u+(g*u)^2 := by
    have small : |g*u| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul hg hu (abs_nonneg _) (by norm_num)).trans (by norm_num)
    linarith only [(abs_le.mp (abs_exp_sub_one_sub_id_le small)).2]
  have first := quad t (abs_le.mpr (by constructor <;> linarith))
  have second := quad (t-2) (abs_le.mpr (by constructor <;> linarith))
  have price : (2*t-t^2)*g^2 ≤ 32*a^2*duration t := by
    have v : Tail.Toss.Legal 0 t := ⟨le_rfl,zero_le_one,pt,ct⟩
    calc
      _ ≤ 2*duration t*(a^2*4^2) := by
        simp only [g,mul_pow]
        exact mul_le_mul (by linarith [sq_nonneg t,v.duration_bounds.1])
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.1 hh.2 2) (sq_nonneg a))
          (by positivity) (by linarith [v.duration_bounds.1])
      _ = _ := by ring
  rw [show r+a*h = c+g*t by unfold c g;ring,
      show r-a*h = c+g*(t-2) by unfold c g;ring,
      exp_add c,exp_add c,exp_add (r+a*(1-t)*h)]
  calc
    _ = exp c * ((1-t/2)*exp (g*t)+t/2*exp (g*(t-2))) := by ring
    _ ≤ exp c * (1+(2*t-t^2)*g^2) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      refine (add_le_add (mul_le_mul_of_nonneg_left first (show 0≤1-t/2 by linarith))
        (mul_le_mul_of_nonneg_left second (show 0≤t/2 by linarith))).trans_eq ?_
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by linarith only [price,add_one_le_exp (32*a^2*duration t)]) (exp_pos _).le

theorem occupy_exp (ok : safe ts) (ha : |a| ≤ 1/8) (b : Bool) (w : ℝ) :
    occupy ts b (fun v => exp (w - 2*a*v)) ≤
      exp (w - a*(ts.map duration).sum + 32*a^2*(ts.map duration).sum +
        (if b then -a else a)*delay ts) := by
  induction ts generalizing b w with
  | nil => simp [occupy,delay]
  | cons t ts ih =>
    obtain ⟨p,q⟩ := ok t List.mem_cons_self
    have good : safe ts := fun s hs => ok s (List.mem_cons_of_mem _ hs)
    let d := if b then duration t else 0
    let l := (ts.map duration).sum
    let r := (w - 2*a*d) - a*l + 32*a^2*l
    let F := fun v => exp (w - 2*a*(d+v))
    have loc (e : Bool) : occupy ts e F ≤ exp (r + (if e then -a else a)*delay ts) := by
      rw [show F = fun v => exp ((w - 2*a*d) - 2*a*v) by
        funext v; simp only [F]; congr 1; ring]
      exact ih good e _
    rw [occupy,delay,List.map_cons,List.sum_cons]
    refine (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (loc b) (show 0≤1-t by linarith))
      (mul_le_mul_of_nonneg_left (loc false) (show 0≤t/2 by linarith)))
      (mul_le_mul_of_nonneg_left (loc true) (show 0≤t/2 by linarith))).trans ?_
    have z := flip_exp (a:=if b then -a else a) r p q
      (by cases b <;> simpa using ha) (delay_bounds good)
    refine le_trans (le_of_eq ?_) (z.trans_eq ?_)
    · cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false,neg_mul,
        neg_neg,sub_eq_add_neg] <;> ring
    · congr 1
      cases b <;> simp only [r,d,l,Bool.false_eq_true,ite_true,ite_false] <;> ring

/-- Restarting the process costs at most 4a per root, including roots
with a short clock or no steps. -/
theorem multi_exp (ns : List ℕ) (w : ℝ) (ha : 0 ≤ a) (small : a ≤ 1/8) :
    multi ns (fun v => exp (w - 2*a*v)) ≤
      exp (w - a*(ns.sum:ℝ) + 32*a^2*(ns.sum:ℝ) + 4*a*ns.length) := by
  induction ns generalizing w with
  | nil => simp [multi]
  | cons n ns ih =>
    let e := w-a*(ns.sum:ℝ)+32*a^2*(ns.sum:ℝ)+4*a*ns.length
    have lim (u : ℝ) : multi ns (fun v => exp (w - 2*a*(u+v))) ≤ exp (e - 2*a*u) := by
      rw [show (fun v => exp (w - 2*a*(u+v))) =
            fun v => exp ((w - 2*a*u) - 2*a*v) by funext v;congr 1;ring]
      refine (ih (w-2*a*u)).trans_eq ?_
      congr 1
      unfold e
      ring
    rw [multi]
    refine (occupy_mono (times_safe n) false lim).trans
      ((occupy_exp (a:=a) (times_safe n) (by rwa [abs_of_nonneg ha]) false e).trans ?_)
    rw [times_total,exp_le_exp]
    simp only [e,Bool.false_eq_true,ite_false,List.sum_cons,Nat.cast_add,
      List.length_cons,Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left (delay_bounds (times_safe n)).2 ha]

/-- Lower tail of the total occupation over all restarted roots. -/
theorem multi_tail {ns : List ℕ} {x u : ℝ} (hx : 0 < x) (sum : (ns.sum:ℝ) ≤ 2*x)
    (hu : 0 ≤ u) (up : u ≤ x) (big : 128*(ns.length:ℝ) ≤ u) :
    1 - exp (-(u^2/(65536*x))) ≤
      multi ns (fun t => if (ns.sum:ℝ)/2 - u/2 ≤ t then 1 else 0) := by
  let a := u/(32768*x)
  have ha : 0 ≤ a := by unfold a; positivity
  have small : a ≤ 1/8 := (div_le_iff₀ (by positivity : 0 < 32768*x)).mpr (by linarith)
  let w := a*((ns.sum:ℝ)-u)
  let F : ℝ → ℝ := fun t => if (ns.sum:ℝ)/2-u/2 ≤ t then 1 else 0
  let G : ℝ → ℝ := fun t => exp (w-2*a*t)
  have mark (t : ℝ) : 1 ≤ F t + G t := by
    unfold F G
    split
    · exact le_add_of_nonneg_right (exp_pos _).le
    · rw [zero_add]
      apply one_le_exp_iff.mpr
      rw [show w-2*a*t=a*((ns.sum:ℝ)-u-2*t) by unfold w;ring]
      exact mul_nonneg ha (by linarith)
  have prob : 1 ≤ multi ns F + multi ns G := by
    rw [← multi_add]
    exact (multi_const ns 1).symm.le.trans (multi_mono ns mark)
  have fee : multi ns G ≤ exp (-(u^2/(65536*x))) := by
    refine (multi_exp ns w ha small).trans (exp_le_exp.mpr ?_)
    have eq : 32768*a*x = u := by unfold a; field_simp
    have fee := mul_le_mul_of_nonneg_left sum (sq_nonneg a)
    have rest := mul_le_mul_of_nonneg_left big ha
    rw [show -(u^2/(65536*x)) = -(a*u/2) by unfold a;field_simp;ring]
    unfold w
    linarith only [rest,fee,congrArg (a*·) eq,mul_nonneg ha hu]
  exact sub_le_iff_le_add.mpr (prob.trans (add_le_add le_rfl fee))

end ThinMatmul.Border.Occupancy
end
