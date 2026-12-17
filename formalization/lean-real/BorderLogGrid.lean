import BorderArea

/-! The logarithmic dot-size grid of Appendix C. One floor discretizes
the log, and the second one makes the resulting length an integer. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace ThinMatmul.Border.Grid
open Real

def tick (F W : ℕ) := ⌊(F:ℝ)*logb 2 W⌋₊
def size (F j : ℕ) := ⌊(2:ℝ)^((j:ℝ)/F)⌋₊
def rounded (F W : ℕ) := size F (tick F W)

theorem tick_upper {F W : ℕ} (p : 0 < W) :
    (tick F W:ℝ) ≤ F*logb 2 W := by
  have e : 1 ≤ (W:ℝ) := by exact_mod_cast p
  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (logb_nonneg (by norm_num) e))

theorem tick_lower {F W : ℕ} (p : 0 < F) :
    logb 2 W - 1/(F:ℝ) ≤ (tick F W:ℝ)/F := by
  have q : (0:ℝ) < F := by exact_mod_cast p
  rw [le_div_iff₀ q,sub_mul,div_mul_cancel₀ _ q.ne']
  linarith [show (F:ℝ)*logb 2 W < tick F W + 1 from Nat.lt_floor_add_one _]

theorem savings {F : ℕ} (hf : 0 < F) :
    (1-1/(F:ℝ)) ≤ (2:ℝ)^(-(1/(F:ℝ))) := by
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  refine le_trans ?_ (add_one_le_exp _)
  have h : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1/(F:ℝ))]

theorem bounds {F W : ℕ} (hf : 0 < F) (p : F ≤ W) :
    (1-2/(F:ℝ))*W ≤ (rounded F W:ℝ) ∧ rounded F W ≤ W := by
  have v := lt_of_lt_of_le hf p
  have q : (0:ℝ) < F := by exact_mod_cast hf
  have u : (0:ℝ) < W := by exact_mod_cast v
  have e := rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≠ 1) u
  constructor
  · have l := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (tick_lower (W:=W) hf)
    rw [sub_eq_add_neg,rpow_add (by norm_num : (0:ℝ)<2),e] at l
    have h := (mul_le_mul_of_nonneg_left (savings hf) u.le).trans l
    have j : (2:ℝ)^((tick F W:ℝ)/F) < rounded F W + 1 := Nat.lt_floor_add_one _
    have m : 1 ≤ (W:ℝ)/F := (one_le_div q).mpr (Nat.cast_le.mpr p)
    have r := h.trans j.le
    simp only [div_eq_mul_inv] at r m ⊢
    linarith only [r,m]
  · have t : (tick F W:ℝ)/F ≤ logb 2 W :=
      (div_le_iff₀ q).mpr (by rw [mul_comm];exact tick_upper v)
    apply Nat.floor_le_of_le
    exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) t).trans_eq e

abbrev Key (F B : ℕ) := Fin 3 × (Fin 3 → Fin (F*B+1))

theorem card (F B : ℕ) : Fintype.card (Key F B) = 3 * (F*B+1)^3 := by
  simp [Key]

def label (F B : ℕ) (o : Fin 3) (V : Box) : Key F B :=
  (o,fun i => ⟨min (tick F (V i)) (F*B),by simp⟩)
def lengths {F B : ℕ} (k : Key F B) : Box := fun i => size F (k.2 i).val

theorem read {F B : ℕ} {o : Fin 3} {V : Box} {i : Fin 3} (p : 0 < V i)
    (cap : logb 2 (V i) ≤ B) : lengths (label F B o V) i = rounded F (V i) := by
  have h : tick F (V i) ≤ F*B := by
    exact_mod_cast (tick_upper (F:=F) p).trans
      (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _))
  unfold lengths label rounded
  simp [min_eq_left h]
end ThinMatmul.Border.Grid
