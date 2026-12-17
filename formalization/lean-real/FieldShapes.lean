import FieldRoots
import MeshResult

/-! The general-shape field clock. The constants work uniformly
when the sum of the outer powers is bounded away from zero.
The word length, the tape addresses, the field table and every
query to the integer generator are all included. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Field
open Real Filter WordRAM Straight
open PackedRam (width blocks lanes blocks_min)
variable {d e f a b c t k h C n p r L w D : ℕ}
variable {x R U V Y z i j l M u : ℝ}
variable {P : ParserCharge} {T : Mesh.Tariff}

def Ready (P : ParserCharge) (T : Mesh.Tariff) (R Y V M : ℝ) : Prop :=
    ∃ C w : ℕ, ∀ᶠ n : ℕ in atTop,
    let h := cut Y n
    let x := logb 2 n
    x ≤ windowRatio Y * ((w*h:ℕ):ℝ) ∧ ((w*h:ℕ):ℝ) ≤ w*x ∧
    ∀ s : Size, s.a+s.b ≤ R → ∀ i j l : ℝ, [i,j,l].Perm [s.a,s.b,s.c] → Y ≤ i+l →
      ∀ p r : ℕ, ∀ hp : 2 ≤ p, 0 < r → ((p^r:ℕ):ℝ) ≤ (n:ℝ)^V →
        Run P T C h w (side (i*x)) (side (j*x)) (side (l*x)) hp r
          ((2:ℝ)^((s.x+M*(logb 2 x/x)^(2/5:ℝ))*x))

theorem height (hn : 1 < (n:ℝ)) (hy : Y ≤ i+l) :
    (n:ℝ)^Y ≤ ((side (i*logb 2 n)*side (l*logb 2 n):ℕ):ℝ) := by
  have eq := Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num)
    (by linarith : 0 < (n:ℝ))
  calc
    _ ≤ (n:ℝ)^(i+l) := rpow_le_rpow_of_exponent_le hn.le hy
    _ = 2^(i*logb 2 n) * 2^(l*logb 2 n) := by
      rw [←rpow_add (by norm_num : (0:ℝ)<2),←add_mul,mul_comm (i+l),
        Real.rpow_mul (by norm_num : (0:ℝ)≤2),eq]
    _ ≤ _ := by rw [Nat.cast_mul]; gcongr <;> exact low_side _

theorem setup (P : ParserCharge) (T : Mesh.Tariff) (hr : 1 ≤ R)
    (hy : 0<Y) (hv : 0 ≤ V) :
    ∃ M : ℝ, 0 ≤ M ∧ Ready P T R Y V M := by
  obtain ⟨M,hm,clock⟩ := Mesh.time P T hr
  let U := 3*R+M
  have hu : 0 ≤ U := by unfold U;linarith
  let C := ⌈2*V*windowRatio Y⌉₊
  let w := wordLimit Y U C (power P T)
  refine ⟨M,hm,C,w,?_⟩
  have lim : Tendsto (fun n : ℕ => logb 2 (n:ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually clock,lim.eventually (eventually_ge_atTop 2),
    eventual_window hy zero_lt_one,eventually_gt_atTop 1] with n hc hx win hn
  have np : 1 < (n:ℝ) := by exact_mod_cast hn
  have nn : 0 < (n:ℝ) := by linarith
  let x := logb 2 n
  have window := win _ _ (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos nn U))
    (Nat.le_ceil ((n:ℝ)^Y))
  obtain ⟨room,lo,hi,top⟩ := available hy hu np window le_rfl (power P T) C
  refine ⟨lo,hi,?_⟩
  intro s hs i j l perm shape p r hp hr' bound
  have vol : 0 < ((p^r:ℕ):ℝ) := by positivity
  have fit := bit_capacity np window.hl
    (show ((r*PackedRam.width p:ℕ):ℝ) ≤ 2*logb 2 ((p^r:ℕ):ℝ) by
      rw [Nat.cast_mul];exact (field_log hp r).2) vol V hv bound
  have actual := win 1 _ (by decide) (height np shape)
  have high : (2:ℝ)^((s.x+M*(logb 2 x/x)^(2/5:ℝ))*x) ≤ (n:ℝ)^U := by
    calc
      _ ≤ (2:ℝ)^(U*x) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (target hx hm s hs) (by change 0 ≤ x;unfold x;linarith))
      _ = _ := by
        rw [mul_comm U,Real.rpow_mul (by norm_num : (0:ℝ)≤2),
          show (2:ℝ)^x = n from Real.rpow_logb (by norm_num) (by norm_num) nn]
  have ok := rooted (P:=P) (T:=T) (i:=i) (j:=j) (l:=l) (w:=w) (C:=C)
    hp hr' (hc s hs i j l perm) window.hh
    (by simpa only [one_mul] using actual.budget) fit room
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left high
      (add_nonneg (Nat.cast_nonneg _) (by norm_num))) top)
  exact ok

theorem clock :
    ∃ T : Mesh.Tariff, Measured T ∧ ∀ R Y V : ℝ, 1 ≤ R → 0 < Y → 0 ≤ V →
      ∃ M : ℝ, 0 ≤ M ∧ Ready (checking T) T R Y V M := by
  obtain ⟨T,meas⟩ := billing (C:=150001) (@Issued)
  exact ⟨T,meas,fun _ _ _ => setup (checking T) T⟩

end ThinMatmul.Aspect.Mesh.Field
