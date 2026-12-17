import ThinMatmulReal
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Shape normalization for Appendices D and J

Here omega denotes the numerical piecewise expression from the cited
rectangular exponent results. This file proves its algebraic properties
and the resulting dimensions, independently of that identification.
-/
namespace ThinMatmul.Shape
open ThinMatmul.MultiState (Leg)
noncomputable section
variable {a b c N : ℝ}

def threshold (a b : ℝ) := a*b/(a+b)
def reciprocalSum (a b c : ℝ) := 1/a + 1/b + 1/c
def curve (a b c : ℝ) := a*b*c/4 * reciprocalSum a b c ^ 2

/-- Any dimension may be thin. For positive sides at most one
of the three strict inequalities can hold. -/
def omega (a b c : ℝ) :=
  if c < threshold a b then a+b
  else if a < threshold b c then b+c
  else if b < threshold c a then c+a
  else curve a b c

theorem threshold_comm (a b : ℝ) : threshold a b = threshold b a := by
  rw [threshold,threshold,mul_comm a,add_comm a]

theorem threshold_bounds (ha : 0 < a) (hb : 0 < b) :
    0 < threshold a b ∧ threshold a b < a ∧ threshold a b < b := by
  have pos := add_pos ha hb
  unfold threshold
  refine ⟨div_pos (mul_pos ha hb) pos,(div_lt_iff₀ pos).mpr ?_,(div_lt_iff₀ pos).mpr ?_⟩
  · nlinarith [sq_pos_of_pos ha]
  · nlinarith [sq_pos_of_pos hb]

theorem curve_swap (a b c : ℝ) : curve a b c = curve b a c := by
  unfold curve reciprocalSum
  ring

theorem curve_cycle (a b c : ℝ) : curve a b c = curve b c a := by
  unfold curve reciprocalSum
  ring

theorem curve_identity (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    curve a b c = (a+b)*(1+(c-threshold a b)^2/(4*threshold a b*c)) := by
  have pos := (threshold_bounds ha hb).1
  have s : reciprocalSum a b c = 1/threshold a b + 1/c := by
    unfold reciprocalSum threshold
    field_simp
    ring
  have e : a*b = (a+b)*threshold a b := by
    unfold threshold
    field_simp
  rw [curve,s,e]
  field_simp
  ring

theorem curve_threshold (ha : 0 < a) (hb : 0 < b) :
    curve a b (threshold a b) = a+b := by
  rw [curve_identity ha hb (threshold_bounds ha hb).1]
  simp

/-- The first two cases of the abstract use the same leading exponent.
The calculation includes a single column and the exact threshold.
No ordering of the two long sides is needed. -/
theorem omega_through_threshold (ha : 0 < a) (hb : 0 < b) {β : ℝ}
    (_hβ : 0 ≤ β) (thin : β ≤ threshold a b) : omega a b β = a+b := by
  rcases lt_or_eq_of_le thin with h | h
  · rw [omega,ite_eq_left h]
  · have pos : 0 < β := h.symm ▸ (threshold_bounds ha hb).1
    have left := (threshold_bounds hb pos).2.2.trans_le (thin.trans
      (threshold_bounds ha hb).2.1.le)
    have right := (threshold_bounds pos ha).2.1.trans_le (thin.trans
      (threshold_bounds ha hb).2.2.le)
    rw [omega,ite_eq_right (not_lt.mpr h.ge),ite_eq_right (not_lt.mpr left.le),
      ite_eq_right (not_lt.mpr right.le),h,curve_threshold ha hb]

theorem area_le_curve (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a+b ≤ curve a b c := by
  rw [curve_identity ha hb hc,mul_add,mul_one]
  have ht := (threshold_bounds ha hb).1
  exact le_add_of_nonneg_right (by positivity)

theorem omega_cycle (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    omega a b c = omega b c a := by
  obtain ⟨_,ab,ac⟩ := threshold_bounds ha hb
  obtain ⟨_,bc,ba⟩ := threshold_bounds hb hc
  obtain ⟨_,ca,cb⟩ := threshold_bounds hc ha
  rw [omega,omega,curve_cycle a]
  split_ifs <;> first | rfl | exfalso; linarith

theorem omega_swap (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    omega a b c = omega b a c := by
  have h := threshold_bounds hb hc
  have k := threshold_bounds hc ha
  rw [omega,omega,curve_swap a,threshold_comm b a,threshold_comm a c,threshold_comm c b,
    add_comm b a,add_comm a c,add_comm c b]
  split_ifs <;> first | rfl | exfalso; linarith

theorem omega_upper (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    omega a b c ≤ curve a b c := by
  unfold omega
  split_ifs
  · exact area_le_curve ha hb hc
  · rw [curve_cycle]; exact area_le_curve hb hc ha
  · rw [curve_cycle,curve_cycle b]; exact area_le_curve hc ha hb
  · exact le_rfl

theorem omega_sorted (hc : 0 < c) (hab : b ≤ a) (hbc : c ≤ b) :
    omega a b c = if c < threshold a b then a+b else curve a b c := by
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  have e : threshold b c ≤ a := (threshold_bounds hb hc).2.1.le.trans hab
  have f : threshold c a ≤ b := (threshold_bounds hc ha).2.1.le.trans hbc
  rw [omega,ite_eq_right (not_lt.mpr e),ite_eq_right (not_lt.mpr f)]

theorem padding (hc : 0 < c) (hab : b ≤ a) (hbc : c ≤ b) :
    let u := max c (threshold a b)
    c ≤ u ∧ u ≤ b ∧ omega a b c = omega a b u ∧ omega a b c = curve a b u := by
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  have fit := max_le hbc (threshold_bounds ha hb).2.2.le
  have pos := hc.trans_le (le_max_left c (threshold a b))
  refine ⟨le_max_left _ _,fit,?_⟩
  rw [omega_sorted hc hab hbc,omega_sorted pos hab fit,ite_eq_right (not_lt.mpr (le_max_right _ _))]
  by_cases e : c < threshold a b
  · rw [ite_eq_left e,max_eq_right e.le,curve_threshold ha hb]; exact ⟨rfl,rfl⟩
  · rw [ite_eq_right e,max_eq_left (le_of_not_gt e)]; exact ⟨rfl,rfl⟩

theorem omega_columns (hc : 0 < c) :
    omega 1 1 c = if c ≤ 1/2 then 2 else 1+c+1/(4*c) := by
  have u := (threshold_bounds (by norm_num : (0:ℝ) < 1) hc).2.1
  have v := (threshold_bounds hc (by norm_num : (0:ℝ) < 1)).2.2
  have e : threshold 1 1 = 1/2 := by norm_num [threshold]
  rw [omega,ite_eq_right (not_lt.mpr u.le),ite_eq_right (not_lt.mpr v.le),e]
  rcases lt_trichotomy c (1/2) with h|h|h
  · rw [ite_eq_left h,ite_eq_left h.le]; norm_num
  · rw [h]; norm_num [curve,reciprocalSum]
  · rw [ite_eq_right (not_lt.mpr h.le),ite_eq_right (not_le.mpr h)]
    unfold curve reciprocalSum
    field_simp
    ring

/-- X, Y, Z exclude respectively the dimensions c, a, b. -/
def target (a b c : ℝ) : Leg → ℝ
  | .x => c
  | .y => a
  | .z => b

def rotate : Leg → Leg
  | .x => .y
  | .y => .z
  | .z => .x

def z (a b c : ℝ) (i : Leg) := (1 / target a b c i) / reciprocalSum a b c
def gain (a b c : ℝ) (i : Leg) := 4 * z a b c (rotate i) * z a b c (rotate (rotate i))

theorem target_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (i : Leg) :
    0 < target a b c i := by
  cases i <;> assumption

theorem reciprocal_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < reciprocalSum a b c := by
  unfold reciprocalSum
  positivity

theorem curve_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < curve a b c := (add_pos ha hb).trans_le (area_le_curve ha hb hc)

theorem z_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (i : Leg) :
    0 < z a b c i :=
  div_pos (one_div_pos.mpr (target_pos ha hb hc i)) (reciprocal_pos ha hb hc)

theorem z_sum (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    z a b c .x + z a b c .y + z a b c .z = 1 := by
  have hp := reciprocal_pos ha hb hc
  simp only [z,target,← add_div]
  rw [show 1/c + 1/a + 1/b = reciprocalSum a b c by unfold reciprocalSum; ring,div_self hp.ne']

theorem z_law (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Gains.Law [.x,.y,.z] (z a b c) := by
  have h := z_sum ha hb hc
  refine ⟨.inr rfl,by decide,?_,?_,?_⟩
  · intro i
    cases i <;> simp
  · simpa [Gains.mass,add_assoc] using h
  · intro i
    have x := z_pos ha hb hc .x
    have y := z_pos ha hb hc .y
    have w := z_pos ha hb hc .z
    refine ⟨(z_pos ha hb hc i).le,?_⟩
    cases i <;> linarith

theorem gain_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (i : Leg) :
    0 < gain a b c i :=
  mul_pos (mul_pos (by norm_num) (z_pos ha hb hc _)) (z_pos ha hb hc _)

theorem gain_identity (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (i : Leg) :
    gain a b c i * curve a b c = target a b c i := by
  have h := reciprocal_pos ha hb hc
  cases i <;> simp only [gain,z,rotate,target,curve] <;> field_simp

theorem gain_target (hc : 0 < c) (hab : b ≤ a) (hbc : c ≤ b) (ht : threshold a b ≤ c)
    (i : Leg) : gain a b c i = target a b c i / omega a b c := by
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  rw [omega_sorted hc hab hbc,ite_eq_right (not_lt.mpr ht)]
  exact (eq_div_iff (curve_pos ha hb hc).ne').mpr (gain_identity ha hb hc i)

theorem pair_bound (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (i : Leg) :
    gain a b c (rotate i) + gain a b c (rotate (rotate i)) = 4*z a b c i*(1-z a b c i) ∧
    4*z a b c i*(1-z a b c i) ≤ 1 := by
  refine ⟨?_,by nlinarith [sq_nonneg (2*z a b c i-1)]⟩
  have h : 1-z a b c i = z a b c (rotate i) + z a b c (rotate (rotate i)) := by
    have := z_sum ha hb hc
    cases i <;> simp only [rotate] <;> linarith
  rw [h]
  cases i <;> simp only [gain,rotate] <;> ring

theorem pair_le_one (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {i j : Leg} (ne : i ≠ j) :
    gain a b c i + gain a b c j ≤ 1 := by
  have h (k : Leg) := (pair_bound ha hb hc k).1.le.trans (pair_bound ha hb hc k).2
  have x := h .x
  have y := h .y
  have w := h .z
  simp only [rotate] at x y w
  cases i <;> cases j <;> first | contradiction | linarith

theorem gain_lt_one (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (i : Leg) :
    gain a b c i < 1 := by
  have e : i ≠ rotate i := by cases i <;> decide
  exact (lt_add_of_pos_right _ (gain_pos ha hb hc _)).trans_le (pair_le_one ha hb hc e)

theorem square : omega 1 1 1 = 9/4 ∧ ∀ i, z 1 1 1 i = 1/3 ∧ gain 1 1 1 i = 4/9 := by
  refine ⟨?_,?_⟩
  · rw [omega_columns (by norm_num)]
    norm_num
  · intro i
    cases i <;> norm_num [gain,z,target,rotate,reciprocalSum]

/-- The ceiling in log cost loses at most one bit in any dimension. -/
def height (a b c N : ℝ) := ⌈omega a b c * Real.logb 2 N⌉₊

theorem round_dimension {w g : ℝ} (hN : 1 ≤ N) (hw : 0 < w) (hg : 0 ≤ g) (small : g ≤ 1) :
    let x := ⌈w * Real.logb 2 N⌉₊
    ⌈N^(g*w)⌉₊ ≤ ⌈(2:ℝ)^(g*x)⌉₊ ∧ ⌈(2:ℝ)^(g*x)⌉₊ ≤ 2*⌈N^(g*w)⌉₊ := by
  let x := ⌈w * Real.logb 2 N⌉₊
  have p : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have t : 0 < (2:ℝ) := by norm_num
  have s : 1 < (2:ℝ) := by norm_num
  have h : N^(g*w) = (2:ℝ)^(g*(w*Real.logb 2 N)) := by
    rw [show g*(w*Real.logb 2 N) = Real.logb 2 N*(g*w) by ring,
      Real.rpow_mul t.le,Real.rpow_logb t s.ne' p]
  have e : 0 ≤ w*Real.logb 2 N := mul_nonneg hw.le (Real.logb_nonneg s hN)
  have lo : g*(w*Real.logb 2 N) ≤ g*x := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hg
  have hi : g*x ≤ g*(w*Real.logb 2 N)+1 := by
    have h' := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one e).le hg
    rw [mul_add,mul_one] at h'
    exact h'.trans (add_le_add_right small _)
  rw [h]
  refine ⟨Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le s.le lo),Nat.ceil_le.mpr ?_⟩
  apply le_trans (Real.rpow_le_rpow_of_exponent_le s.le hi)
  rw [Real.rpow_add t,Real.rpow_one,mul_comm]
  push_cast
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) t.le

/-- Each requested side fits its pair size after padding. The padded
side is rounded up by a factor of at most two. -/
theorem dimensions (hN : 1 ≤ N) (hc : 0 < c) (hab : b ≤ a) (hbc : c ≤ b) (i : Leg) :
    let u := max c (threshold a b)
    let x := height a b c N
    ⌈N^(target a b c i)⌉₊ ≤ ⌈(2:ℝ)^(gain a b u i*x)⌉₊ ∧
    ⌈(2:ℝ)^(gain a b u i*x)⌉₊ ≤ 2*⌈N^(target a b u i)⌉₊ := by
  have hb := hc.trans_le hbc
  have ha := hb.trans_le hab
  let u := max c (threshold a b)
  have hu : 0 < u := hc.trans_le (le_max_left _ _)
  have size : target a b c i ≤ target a b u i := by
    cases i
    · exact le_max_left _ _
    · exact le_rfl
    · exact le_rfl
  have law : omega a b c = curve a b u := (padding hc hab hbc).2.2.2
  have r := round_dimension hN (curve_pos ha hb hu)
    (gain_pos ha hb hu i).le (gain_lt_one ha hb hu i).le
  dsimp only at r
  rw [gain_identity ha hb hu,← law] at r
  exact ⟨(Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hN size)).trans r.1,r.2⟩

theorem square_dimensions (hN : 1 ≤ N) :
    let x := ⌈(9/4:ℝ)*Real.logb 2 N⌉₊
    ⌈N⌉₊ ≤ ⌈(2:ℝ)^((4/9:ℝ)*x)⌉₊ ∧
    ⌈(2:ℝ)^((4/9:ℝ)*x)⌉₊ ≤ 2*⌈N⌉₊ := by
  have h := round_dimension (w := 9/4) (g := 4/9) hN (by norm_num) (by norm_num) (by norm_num)
  rwa [show (4/9:ℝ)*(9/4) = 1 by norm_num,Real.rpow_one] at h

/-- Feed the shape law to the actual dyadic mesh. Twice the mixed
total gives the target pair gain up to an absolute error. -/
theorem mesh_gains (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    let l := Dyadic.times ℝ (Dyadic.schedule (Dyadic.level n) n)
    ∃ s : List (ℝ × Leg), s.map Prod.fst = l ∧
      ∀ i, |2*(Gains.evaluate RealScores.logarithm (z a b c) s).b
        (rotate i) (rotate (rotate i)) - gain a b c i * (n * Real.log 2)| ≤ 6212 := by
  let l := Dyadic.times ℝ (Dyadic.schedule (Dyadic.level n) n)
  obtain ⟨_,mesh,_,duration,_,cubes⟩ := Dyadic.totals RealScores.logarithm hn
  obtain ⟨s,eq,_,pairs⟩ := Gains.balancing RealScores.logarithm (z_law ha hb hc) mesh
  refine ⟨s,eq,?_⟩
  intro i
  have ne : rotate i ≠ rotate (rotate i) := by cases i <;> decide
  have e := pairs _ _ ne
  rw [duration] at e
  change Gains.Within (10+1032*Gains.cubes l)
    ((Gains.evaluate RealScores.logarithm (z a b c) s).b (rotate i) (rotate (rotate i)) -
      2*z a b c (rotate i)*z a b c (rotate (rotate i)) * (n * Real.log 2)) at e
  change Gains.cubes l ≤ 3 at cubes
  unfold Gains.Within at e
  unfold gain
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-! ## Area normalization below the threshold -/

def rho (a b : ℝ) := b/(a+b)
def p₁ (ρ : ℝ) := 2*(1-ρ)
def p₂ (ρ : ℝ) := 2*ρ
def kappa (ρ : ℝ) := 2*ρ*(1-ρ)
def scale (a b : ℝ) := (a+b)/2
def gap (a b β : ℝ) := 2*(threshold a b-β)/(a+b)

theorem area (ρ : ℝ) : p₁ ρ + p₂ ρ = 2 ∧ threshold (p₁ ρ) (p₂ ρ) = kappa ρ := by
  have e : p₁ ρ + p₂ ρ = 2 := by unfold p₁ p₂; ring
  refine ⟨e,?_⟩
  rw [threshold,e]
  unfold p₁ p₂ kappa
  ring

theorem normalize (ha : 0 < a) (hb : 0 < b) :
    let ρ := rho a b
    0 < ρ ∧ ρ < 1 ∧ scale a b * p₁ ρ = a ∧ scale a b * p₂ ρ = b ∧
      scale a b * kappa ρ = threshold a b := by
  have pos := add_pos ha hb
  refine ⟨div_pos hb pos,(div_lt_one pos).mpr (by linarith),?_,?_,?_⟩
  all_goals
    simp only [scale,p₁,p₂,kappa,threshold,rho]
    field_simp
    <;> ring

theorem normalize_square : rho 1 1 = 1/2 ∧ kappa (rho 1 1) = 1/2 ∧ threshold 1 1 = 1/2 := by
  norm_num [rho,kappa,threshold]

variable {β : ℝ}

theorem normalize_gap (ha : 0 < a) (hb : 0 < b) (hβ : 0 ≤ β) (thin : β < threshold a b) :
    0 < gap a b β ∧ gap a b β ≤ kappa (rho a b) ∧
      scale a b * (kappa (rho a b) - gap a b β) = β := by
  have hs : 0 < scale a b := by unfold scale; positivity
  have pos := add_pos ha hb
  have sub := sub_pos.mpr thin
  have he : scale a b * (kappa (rho a b) - gap a b β) = β := by
    rw [mul_sub,(normalize ha hb).2.2.2.2]
    unfold scale gap
    field_simp
    ring
  refine ⟨by unfold gap; positivity,?_,he⟩
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (he.symm ▸ hβ) hs)

theorem normalized_dimensions (hN : 0 ≤ N) (ha : 0 < a) (hb : 0 < b)
    (hβ : 0 ≤ β) (thin : β < threshold a b) :
    let M := N^(scale a b)
    let ρ := rho a b
    M^2 = N^(a+b) ∧ ⌈M^(p₁ ρ)⌉₊ = ⌈N^a⌉₊ ∧ ⌈M^(p₂ ρ)⌉₊ = ⌈N^b⌉₊ ∧
      ⌊M^(kappa ρ-gap a b β)⌋₊ = ⌊N^β⌋₊ := by
  obtain ⟨_,_,u,v,_⟩ := normalize ha hb
  have w := (normalize_gap ha hb hβ thin).2.2
  dsimp only
  rw [← Real.rpow_mul_natCast hN,← Real.rpow_mul hN,← Real.rpow_mul hN,
    ← Real.rpow_mul hN,u,v,w]
  have e : scale a b * ((2:ℕ):ℝ) = a+b := by unfold scale; push_cast; ring
  simp only [e, and_self]

theorem saving_rescale (ha : 0 < a) (hb : 0 < b) (β K₂ : ℝ) :
    scale a b * (gap a b β ^ 3 / K₂) =
      4*(threshold a b-β)^3 / ((a+b)^2*K₂) := by
  have pos := add_pos ha hb
  unfold scale gap
  by_cases h : K₂ = 0
  · simp [h]
  · field_simp
    ring

theorem normalized_products (hN : 0 ≤ N) (ha : 0 < a) (hb : 0 < b) (β K₂ C : ℝ) :
    let M := N^(scale a b)
    M^2*(1+C*M^(-(gap a b β ^ 3 / K₂))) =
      N^(a+b)*(1+C*N^(-(4*(threshold a b-β)^3 / ((a+b)^2*K₂)))) := by
  dsimp only
  rw [← Real.rpow_mul_natCast hN,← Real.rpow_mul hN,mul_neg,saving_rescale ha hb]
  have e : scale a b * ((2:ℕ):ℝ) = a+b := by unfold scale; push_cast; ring
  rw [e]

theorem normalized_work (hN : 0 < N) (ha : 0 < a) (hb : 0 < b)
    (hβ : 0 ≤ β) (thin : β ≤ threshold a b) (loss : ℝ) :
    (N^(scale a b))^2 * N^loss = N^(omega a b β + loss) := by
  rw [omega_through_threshold ha hb hβ thin, ← Real.rpow_mul_natCast hN.le]
  have eq : scale a b * ((2:ℕ):ℝ) = a+b := by unfold scale; push_cast; ring
  rw [eq]
  exact (Real.rpow_add hN _ _).symm

end
end ThinMatmul.Shape
