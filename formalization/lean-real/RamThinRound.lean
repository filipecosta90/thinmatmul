import RamThinCircuit

/-! Rounded roots and packed row lengths in binary logarithms. -/
namespace ThinMatmul.WordRAM
open Real Cascade Straight PackedRam
noncomputable section

variable {a b c d e f h t N : ℕ} {x y u v ρ ε δ R K A B γ : ℝ}


theorem lg_nonneg (ha : 0 < a) : 0 ≤ lg a :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ a by omega))

theorem lg_pow (a t : ℕ) : lg (a^t) = t*lg a := by rw [lg,Nat.cast_pow,logb_pow,lg]

theorem lg_mul (ha : 0 < a) (hb : 0 < b) : lg (a*b) = lg a + lg b := by
  rw [lg,Nat.cast_mul,logb_mul (by positivity) (by positivity),lg,lg]

theorem lg_two : lg 2 = 1 := by
  norm_num [lg,Real.logb,(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

theorem rounded_shape (ht : 0 < t) (hd : 0 < d) :
    ∃ a : ℕ, RoundedRoot d t a ∧ 0 < a ∧ lg d / t ≤ lg a ∧ lg a ≤ lg d / t + 1 := by
  have big : ∃ a : ℕ, d ≤ a^t := ⟨d,Nat.le_self_pow (by omega) _⟩
  let a := Nat.find big
  have ha : d ≤ a^t := Nat.find_spec big
  have ap : 0 < a := by
    by_contra! bad
    rw [show a=0 by omega,zero_pow ht.ne'] at ha
    omega
  have root : RoundedRoot d t a :=
    ⟨ha,lt_of_not_ge (Nat.find_min big (m:=a-1) (by change a-1 < a;omega))⟩
  have small := ((lg_le hd (show 0 < a^t by positivity)).mpr ha)
  have large := (lg_le (show 0 < a^t by positivity)
    (show 0 < 2^t*d by positivity)).mpr (root_bound root)
  rw [lg_pow] at small
  rw [lg_pow,lg_mul (by positivity) hd,lg_pow,lg_two] at large
  have tp : 0 < (t:ℝ) := by positivity
  refine ⟨a,root,ap,(div_le_iff₀ tp).mpr (by linarith),?_⟩
  rw [← sub_le_iff_le_add,le_div_iff₀ tp]
  linarith

theorem grouped_shape {g : ℕ} (ht : 0 < t) (hf : 0 < f) (hg : 0 < g) (fit : g ≤ h) :
    ∃ c : ℕ, RoundedRoot (blocks f g) t c ∧ 0 < c ∧
      lg f / t - lg h / t ≤ lg c ∧ lg c ≤ lg f / t + 1 := by
  have h₀ := (blocks_bounds f hg).1
  have bp : 0 < blocks f g := Nat.pos_of_mul_pos_right (hf.trans_le h₀)
  obtain ⟨c,r,p,u,v⟩ := rounded_shape ht bp
  have le : blocks f g ≤ f := blocks_min hg (Nat.le_mul_of_pos_right f hg)
  have z := (lg_le hf (show 0 < blocks f g * g by positivity)).mpr h₀
  rw [lg_mul bp hg] at z
  refine ⟨c,r,p,le_trans ?_ u,v.trans (add_le_add_left
    (div_le_div_of_nonneg_right ((lg_le bp hf).mpr le) (by positivity)) _)⟩
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [(lg_le hg (hg.trans_le fit)).mpr fit]) (by positivity)

end
end ThinMatmul.WordRAM
