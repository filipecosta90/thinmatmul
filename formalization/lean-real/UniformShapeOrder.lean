import UniformShapeSigned
import UniformShapeRoots

/-! One integer word length suffices simultaneously for the template
search, the powers used to select the root dimensions, and the data. -/
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 360000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Transition
open Real Filter WordRAM Straight
variable {A B ε V X x M : ℝ} {n e h C k w : ℕ} {P : ParserCharge} {T : Tariff}

noncomputable def error (M x : ℝ) := 2+M*(logb 2 x/x)^(2/5:ℝ)

theorem error_le (hx : 2 ≤ x) (hm : 0≤M) : error M x ≤ 2+M := by
  have h₀ : 0 < x := by linarith
  have l : logb 2 x ≤ x :=
    (logb_le_logb_of_le (by norm_num) h₀
      (show x ≤ 2+x by linarith)).trans (Aspect.log_le hx)
  have f : (logb 2 x / x)^(2/5:ℝ) ≤ 1 :=
    Real.rpow_le_one (div_nonneg (Real.logb_nonneg (by norm_num) (by linarith)) h₀.le)
      ((div_le_one h₀).mpr l) (by norm_num)
  exact add_le_add_right (mul_le_of_le_one_right hm f) _

theorem scale (hn : 0<(n:ℝ)) (a : ℝ) :
    (2:ℝ)^(a*logb 2 n) = (n:ℝ)^a := by
  rw [mul_comm a,Real.rpow_mul (by norm_num : (0:ℝ)≤2),
    Real.rpow_logb (by norm_num) (by norm_num) hn]

theorem side_eq (hn : 0<(n:ℝ)) (a : ℝ) :
    side (a*logb 2 n) = ⌈(n:ℝ)^a⌉₊ := by rw [side,scale hn]

def fullRate (C k : ℕ) := intRate C k + Transition.rootRate (k+3)
def envelope (C k : ℕ) := fullRate C k + 2^(k+3)

structure Room (P : ParserCharge) (T : Tariff) (C w n : ℕ) (M : ℝ) : Prop where
  big : 1 < (n:ℝ)
  size : 2 ≤ logb 2 n
  hh : 0 < cut 1 n
  hl : logb 2 n ≤ windowRatio 1 * cut 1 n
  lower : logb 2 n ≤ windowRatio 1*((w*cut 1 n:ℕ):ℝ)
  upper : ((w*cut 1 n:ℕ):ℝ) ≤ w*logb 2 n
  room : capacity (cut 1 n) C ≤ 2^(w*cut 1 n)
  limit : ((envelope C (power P T):ℝ)+1024)*(2:ℝ)^(error M (logb 2 n)*logb 2 n) <
    ((2^(w*cut 1 n):ℕ):ℝ)
  budget : ∀ i j : ℝ, i+j=2 → 2^(16*cut 1 n) ≤ side (i*logb 2 n)*side (j*logb 2 n)
  pay : ∀ A B ε : ℝ, 0<A → 0<B → A+B=2 → 0<ε → ε≤A*B/2 →
    ∀ e : ℕ, 0<e → (e:ℝ) ≤ (n:ℝ)^(A*B/2-ε) →
    Paid P T A (logb 2 e/logb 2 n) B (logb 2 n) (error M (logb 2 n))

theorem four (R X Y : ℝ) (C L : ℕ) : 4 ≤ wordScale R X Y C L := by
  unfold wordScale
  omega

theorem protect (V : ℝ) (C L : ℕ) (hu : 0≤V)
    (win : Window n 1 1 ⌈(n:ℝ)^V⌉₊ ⌈(n:ℝ)^(1:ℝ)⌉₊ h)
    {z : ℝ} (hz : z ≤ (n:ℝ)^V) :
    let w := wordScale (windowRatio 1) V 1 C L
    capacity h C ≤ 2^(w*h) ∧ logb 2 n ≤ windowRatio 1*((w*h:ℕ):ℝ) ∧
    ((w*h:ℕ):ℝ) ≤ w*logb 2 n ∧ ((L:ℝ)+1024)*z < ((2^(w*h):ℕ):ℝ) := by
  let d := ⌈(n:ℝ)^V⌉₊
  let f := ⌈(n:ℝ)^(1:ℝ)⌉₊
  have hf : 0 < f := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by linarith [win.hn]) _)
  have bound := address_bound win hu zero_le_one le_rfl le_rfl (le_refl (L*(d*f))) C
  refine ⟨bound.room,bound.lower,bound.upper,?_⟩
  have high : z ≤ ((d*f:ℕ):ℝ) := hz.trans
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hf)))
  refine (mul_le_mul_of_nonneg_left high (by positivity)).trans_lt ?_
  rw [add_mul]
  have room : L*(d*f)+1024*(d*f) < 2^(wordScale (windowRatio 1) V 1 C L*h) := bound.addresses
  exact_mod_cast room

theorem height (hn : 1 < (n:ℝ)) {i j : ℝ} (s : i+j=2) :
    (n:ℝ)^(1:ℝ) ≤ ((side (i*logb 2 n)*side (j*logb 2 n):ℕ):ℝ) := by
  apply le_trans (rpow_le_rpow_of_exponent_le hn.le (by linarith : (1:ℝ) ≤ i+j))
  rw [←scale (by linarith : 0 < (n:ℝ)),add_mul,rpow_add (by norm_num : (0:ℝ)<2),Nat.cast_mul]
  exact mul_le_mul (low_side _) (low_side _) (by positivity) (by positivity)

theorem setup (P : ParserCharge) (T : Tariff) (C : ℕ) :
    ∃ (w : ℕ) (M : ℝ), 4 ≤ w ∧ 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop, Room P T C w n M := by
  obtain ⟨M,hm,clock⟩ := time P T
  let U := 2+M
  let L := envelope C (power P T)
  let w := wordScale (windowRatio 1) U 1 C L
  have hu : 0 ≤ U := by unfold U; linarith
  refine ⟨w,M,four ..,hm,?_⟩
  have lim : Tendsto (fun n : ℕ => logb 2 (n:ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually clock,lim.eventually (eventually_ge_atTop 2),
    eventual_window zero_lt_one zero_lt_one,eventually_gt_atTop 1] with n hc hx win hn
  have np : 1 < (n:ℝ) := by exact_mod_cast hn
  have nn : 0 < (n:ℝ) := by linarith
  let d := ⌈(n:ℝ)^U⌉₊
  let f := ⌈(n:ℝ)^(1:ℝ)⌉₊
  have window := win d f (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos nn U))
    (Nat.le_ceil ((n:ℝ)^(1:ℝ)))
  have high : (2:ℝ)^(error M (logb 2 n)*logb 2 n) ≤ (n:ℝ)^U := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (mul_le_mul_of_nonneg_right (error_le hx hm) (logb_pos (by norm_num) np).le)) ?_
    exact (scale nn _).le
  obtain ⟨room,lo,hi,limit⟩ := protect U C L hu window high
  refine ⟨np,hx,window.hh,window.hl,lo,hi,room,limit,?_,?_⟩
  · intro i j s
    have pick := win 1 _ (by decide) (height np s)
    simpa only [one_mul] using pick.budget
  intro A B ε ha hb ab hp cap e he fit
  exact hc A B ε ha hb ab hp cap e he (fit.trans_eq (scale nn _).symm)

end ThinMatmul.Aspect.Mesh.Transition
