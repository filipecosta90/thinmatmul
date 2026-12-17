import TossRootBook

/-! The same deviation bound applies to a root and to every truncated
root. For short prefixes it holds pointwise. For long ones we optimize
the exponential parameter, except that the residual has bounded variance. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
namespace ThinMatmul.Border.Tail.Toss.Root
open Real
open Occupancy (duration occupy)
open Gains (A B)
noncomputable section
variable {δ σ x t c C L : ℝ} {n k : ℕ} {ts : List ℝ} {a b : Jobs} {w : List Bool}

def radius (L d : ℝ) := 1024*√(d*L)
def bar (m : Axis) (L d : ℝ) :=
  if m = .residual then min (radius L d) (1024*L) else radius L d

def fail (σ L d : ℝ) (m : Axis) (p : Data) :=
  if |value σ m d p| ≤ bar m L d then (0:ℝ) else 1

theorem fail_nonneg (σ L d : ℝ) (m : Axis) (p : Data) : 0 ≤ fail σ L d m p := by
  unfold fail; split <;> norm_num

theorem zero (ok : ∀ t∈ts, Legal σ t) (m : Axis) (b : Mark) (F : Data → ℝ)
    (h : ∀ p, |value σ m (length ts) p| ≤ 16*length ts → F p = 0) :
    play σ ts b F = 0 := by
  induction ts generalizing b F with
  | nil =>
    apply h
    cases m <;> simp [length,value]
  | cons t ts ih =>
    rw [List.forall_mem_cons] at ok
    rw [play,←toss_const σ t 0]
    congr 1
    funext d
    apply ih ok.2
    intro p hp
    apply h
    rw [show length (t::ts) = duration t + length ts by simp [length],value_add]
    refine (abs_add_le _ _).trans ((add_le_add (ok.1.size m b d) hp).trans ?_)
    linarith only [ok.1.duration_bounds.1]

theorem short {d : ℝ} (m : Axis) (p : 0≤d) (h : d≤L) :
    16*d ≤ bar m L d := by
  have nl := p.trans h
  have sq : d≤√(d*L) := (Real.le_sqrt p (by positivity)).mpr
    (by nlinarith [mul_le_mul_of_nonneg_left h p])
  have rd : 16*d≤radius L d := by unfold radius; linarith
  unfold bar
  split
  · exact le_min rd (by linarith)
  exact rd

theorem tilt {d : ℝ} (m : Axis) (p : 1≤L) (h : L≤d) :
    ∃ r : ℝ, 0≤r ∧ r≤1/16 ∧
      32 + 32*r^2*weight m*d - r*bar m L d ≤ -12*L := by
  have nl : 0<L := by linarith
  have nd := nl.trans_le h
  have low : L ≤ √(d*L) := (Real.le_sqrt nl.le (by positivity)).mpr
    (by nlinarith [mul_le_mul_of_nonneg_right h nl.le])
  by_cases hm : m=.residual
  · subst m
    refine ⟨1/16, by norm_num, le_rfl, ?_⟩
    have cmp : 1024*L≤radius L d := mul_le_mul_of_nonneg_left low (by norm_num)
    simp only [weight,bar,min_eq_right cmp,↓reduceIte]
    linarith
  have high : √(d*L) ≤ d := (Real.sqrt_le_iff).mpr ⟨nd.le,by
    nlinarith [mul_le_mul_of_nonneg_left h nd.le]⟩
  let a := √(d*L)/(16*d)
  refine ⟨a, by unfold a; positivity, ?_, ?_⟩
  · rw [show a=√(d*L)/(16*d) from rfl,div_le_iff₀ (by positivity)]
    linarith
  have sq := Real.sq_sqrt (mul_nonneg nd.le nl.le)
  have first : 32*a^2*1*d = L/8 := by
    unfold a; field_simp; nlinarith only [sq]
  have second : a*radius L d = 64*L := by
    unfold a radius; field_simp; nlinarith only [sq]
  simp only [weight,bar,hm,↓reduceIte,first,second]
  linarith

theorem length_nn (ok : ∀ t∈ts, Legal σ t) : 0≤length ts := by
  apply List.sum_nonneg
  intro t ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  exact (ok s hs).pos.le.trans (ok s hs).duration_bounds.1
theorem log_controls (hx : 2≤x) (hl : Real.logb 2 (2+x) ≤ L) :
    1≤L ∧ Real.log x ≤ L := by
  have px : 0<x := by linarith
  have l : 1≤Real.logb 2 (2+x) := by
    rw [le_logb_iff_rpow_le (by norm_num) (by linarith),Real.rpow_one]
    linarith
  have le : Real.log x ≤ Real.log (2+x) := Real.log_le_log px (by linarith)
  have eq : Real.log (2+x) = Real.logb 2 (2+x)*Real.log 2 := by
    rw [Real.logb,div_mul_cancel₀ _ Toss.log_pos.ne']
  exact ⟨l.trans hl,le.trans <| eq.le.trans <|
    (mul_le_of_le_one_right (by linarith) log_bounds.2).trans hl⟩

theorem expense (hx : 2≤x) (hl : Real.logb 2 (2+x) ≤ L) :
    exp (-12*L) ≤ 1/x^12 := by
  have g := (log_controls hx hl).2
  have px : 0<x := by linarith
  refine (exp_le_exp.mpr (show -12*L≤ -12*Real.log x by linarith)).trans_eq ?_
  rw [neg_mul,Real.exp_neg,show (12:ℝ)=((12:ℕ):ℝ) by norm_num,Real.exp_nat_mul,
    Real.exp_log px,← one_div]

theorem mgf (lo : 0≤σ) (hi : σ≤1) (ok : ∀ t∈ts, Legal σ t)
    (sz : squares ts ≤ 10) (m : Axis) {r : ℝ} (ha : |r|≤1/16) (R : ℝ) :
    play σ ts none (fun p => Real.exp (r*value σ m (length ts) p - R)) ≤
      Real.exp (32 + 32*r^2*weight m*length ts - R) := by
  have b := moments lo hi ok ha none m
  have shift := (abs_le.mp (small_initial lo hi ha m none)).2
  simp only [sub_eq_neg_add,Real.exp_add]
  rw [play_scale]
  refine (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le).trans ?_
  simp only [← exp_add,exp_le_exp]
  linarith

theorem per_test (hx : 2≤x) (hl : Real.logb 2 (2+x) ≤ L)
    (lo : 0≤σ) (hi : σ≤1) (ok : ∀ t∈ts, Legal σ t)
    (sz : squares ts ≤ 10) (m : Axis) :
    play σ ts none (fail σ L (length ts) m) ≤ 1/x^12 + 1/x^12 := by
  rcases le_total (length ts) L with h|h
  · rw [zero ok m]
    · positivity
    intro p hp
    exact ite_eq_left (hp.trans (short m (length_nn ok) h))
  obtain ⟨r,pos,small,cost⟩ := tilt m (log_controls hx hl).1 h
  let R := r*bar m L (length ts)
  let F := fun a p => Real.exp (a*value σ m (length ts) p - R)
  have bound (a : ℝ) (e : |a|=r) : play σ ts none (F a) ≤ 1/x^12 := by
    have sq : a^2=r^2 := by rw [←e,sq_abs]
    apply (mgf lo hi ok sz m (e.le.trans small) R).trans
    rw [sq]
    exact (Real.exp_le_exp.mpr cost).trans (expense hx hl)
  have top : |r|=r := abs_of_nonneg pos
  exact le_trans (b:=play σ ts none (fun p => F r p + F (-r) p))
    (play_mono ok _ (by
      intro p
      unfold fail
      have a := (exp_pos (r*value σ m (length ts) p - R)).le
      have b := (exp_pos (-r*value σ m (length ts) p - R)).le
      split
      · exact add_nonneg a b
      next u =>
        rw [abs_le,not_and_or] at u
        unfold F R
        rcases u with l|l
        · apply le_add_of_nonneg_of_le a
          apply Real.one_le_exp_iff.mpr
          linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge l) pos]
        apply le_add_of_le_of_nonneg _ b
        exact Real.one_le_exp_iff.mpr (sub_nonneg.mpr
          (mul_le_mul_of_nonneg_left (le_of_not_ge l) pos))))
    (by rw [play_add];exact add_le_add (bound r top) (bound _ ((abs_neg _).trans top)))

end
end ThinMatmul.Border.Tail.Toss.Root
