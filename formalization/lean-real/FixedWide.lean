import FixedTape

/-! The same fixed power works throughout a compact range of
column exponents. The width depends only on the input bit bound. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4200
namespace ThinMatmul.WordRAM.Fixed
open PackedRam (width lanes rowOrder times matrix)
open PackedRam.Integer (bits bits_bound room recover magnitude center map_rows)
open Straight (Grid)
open Signed (coeff encodeInt)
variable {n m d e f a b c v H C h k W L D t : ℕ}

open Real Filter Aspect Straight
variable {w x β B : ℝ} {J : ℕ} {Q : MM a b c}

variable {P : Mesh.ParserCharge} {T : Mesh.Tariff}

def scale (J : ℕ) := 35+64*J
def rate (J k : ℕ) := 4*wideRate (scale J) (k+3) (rootPrice k)+320

theorem rate_cast (J k : ℕ) : (rate J k:ℝ) =
    4*(wideRate (scale J) (k+3) (rootPrice k):ℝ)+320 := by
  unfold rate
  push_cast
  rfl

def General (P : Mesh.ParserCharge) (T : Mesh.Tariff) (J n H : ℕ) (β w : ℝ) : Prop :=
  let x := logb 2 n
  let k := Mesh.power P T
  let a := side (1*(x/(k+3:ℕ)))
  let c := side (β*(x/(k+3:ℕ)))
  let Q := (Mesh.build a a c).P
  let m := side (β*x)
  Wide (scale J) (measured n n) n m H k Q (Mesh.charge P T a a c) (rate J k * (2:ℝ)^(w*x))

theorem paid {M : ℝ} (hn : 65537 ≤ n) (small : H ≤ n^J)
    (lo : 1/2 ≤ β) (hm : 0 ≤ M)
    (hw : w = 1+β+1/(4*β)+M*(logb 2 (logb 2 n)/logb 2 n)^(2/5:ℝ))
    (bill : Mesh.Paid P T 1 1 β (logb 2 n) w) :
    General P T J n H β w := by
  let x := logb 2 n
  have hg : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have hx : 1 ≤ logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith : 0 < (n:ℝ)),rpow_one]
    exact_mod_cast (show 2 ≤ n by omega)
  have hn' := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hx
  have bp : 0 < β := by linarith
  have excess : 0 ≤ M*(logb 2 (logb 2 n)/logb 2 n)^(2/5:ℝ) := by positivity
  have a : 1-β ≤ 1/(4*β) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2*β-1)]
  obtain ⟨eq,sq,nm⟩ := sides hn lo (show 2 ≤ w by linarith)
    (show 1+β ≤ w by linarith [show 0 < 1/(4*β) by positivity])
  have q := (split hn)
  have bound : 2^(16*measured n n) ≤ side (1*x)*side (β*x) :=
    q.2.1.trans (eq.symm.le.trans (Nat.le_mul_of_pos_right _ (side_pos _)))
  have short : lengthBits 0 (Monic.data (legal n H)) ≤ scale J*measured n n := by
    rw [span];exact size hn small
  have pos : 0 < lengthBits 0 (Monic.data (legal n H)) := by rw [span]; unfold bits;omega
  have out := bill.2.2 q.1 bound pos short (Monic.data_valid (legal n H))
  rw [eq] at out
  unfold General
  dsimp only
  rw [rate_cast]
  exact use_tape out sq nm

theorem columns (P : Mesh.ParserCharge) (T : Mesh.Tariff) (hb : 1/2 ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop, ∀ β : ℝ, 1/2 ≤ β → β ≤ B →
      ∀ J H : ℕ, H ≤ n^J → General P T J n H β
        (1+β+1/(4*β)+M*(logb 2 (logb 2 n)/logb 2 n)^(2/5:ℝ)) := by
  obtain ⟨M,hm,clock⟩ := Mesh.columns P T hb
  have lim : Tendsto (fun n : ℕ => logb 2 (n:ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine ⟨M,hm,?_⟩
  filter_upwards [lim.eventually clock,eventually_ge_atTop 65537] with n hc hn
  exact fun β h h' _ _ small => paid hn small h hm rfl (hc β h h')

end ThinMatmul.WordRAM.Fixed
