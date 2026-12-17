import BorderLogGrid

/-! A sufficient reserve test entirely in terms of ideal prefix products.
The reserve U can be taken as H^(1/4) whenever 2(s+1)F ≤ H^(3/4). -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ThinMatmul.Border
variable {s F H : ℕ} {S : Series s} {V : Box} {w : List Bool} {U : ℝ}

def repeated (H : ℕ) : Box := fun _ => H
namespace Grid
def loss (F : ℕ) := 2 / (F:ℝ)
def perSplit (F s : ℕ) := 1/(((s:ℝ)+1)*F)

theorem range (hF : 4 ≤ F) : 0 ≤ loss F ∧ loss F ≤ 1/2 := by
  unfold loss
  have : (4:ℝ) ≤ F := by exact_mod_cast hF
  constructor
  · positivity
  · exact (div_le_iff₀ (by linarith : 0 < (F:ℝ))).mpr (by linarith)

theorem charged (s : ℕ) (hF : 4 ≤ F) : s * perSplit F s ≤ loss F := by
  have : (0:ℝ) < F := by exact_mod_cast (show 0 < F by omega)
  unfold perSplit loss
  field_simp
  linarith
end Grid

namespace Series
open Grid
theorem max_width (S : Series s) (cap : ∀ d < s, S.p d ≤ H) (z : List Bool) (i : Fin 3) :
    ((S.policy ℚ).prefixAt z).width i ≤ H := by
  unfold Policy.width
  rw [Policy.prefix_task,Policy.prefix_tree,List.append_nil]
  by_cases hz : z.length < s
  · by_cases ne : S.target z.length ≠ S.output z
    · simp only [policy,dite_eq_left hz,dite_eq_left ne,move]
      have := S.width _ hz
      by_cases hit : i = (S.tree z).held
      · simp only [hit,ite_true];exact (Nat.sub_add_cancel (by omega : 1 ≤ S.p z.length)).le.trans (cap _ hz)
      simp only [hit,ite_false,Nat.zero_le]
    simp only [policy,dite_eq_left hz,dite_eq_right ne,Nat.zero_le]
  simp [policy,hz]

structure Guard (S : Series s) (V : Box) (w : List Bool) (F H : ℕ) (U : ℝ) : Prop where
  valid : w ∈ (S.policy ℚ).paths s
  scale : 4 ≤ F
  positive : 0 < U
  width : ∀ d < s, S.p d ≤ H
  reserve : 2*((s:ℝ)+1)*F*U ≤ H
  funds : ∀ i, H^2 ≤ V i
  mass : ∀ i, 1 ≤ U*S.tree.mass i w
  ideal : ∀ i z, z <+: w → 1 ≤ U*S.growth i z

namespace Guard
variable (g : S.Guard V w F H U)
include g

theorem scale_pos : 0 < (F:ℝ) := by
  have := g.scale
  exact_mod_cast (show 0 < F by omega)

theorem height : 0 < (H:ℝ) := by
  have := g.scale_pos
  have := g.positive
  exact lt_of_lt_of_le (by positivity) g.reserve

theorem strong_mass (i : Fin 3) :
    2*((s:ℝ)+1)*F ≤ H*S.tree.mass i w := by
  apply le_of_mul_le_mul_right _ g.positive
  calc
    _ ≤ (H:ℝ) := g.reserve
    _ ≤ (H:ℝ)*(U*S.tree.mass i w) := le_mul_of_one_le_right (Nat.cast_nonneg _) (g.mass i)
    _ = _ := by ring

theorem strong_dot (i : Fin 3) (z : List Bool) (h : z <+: w) :
    2*((s:ℝ)+1)*F*H ≤ V i*S.growth i z := by
  apply le_of_mul_le_mul_right _ g.positive
  calc
    _ = 2*((s:ℝ)+1)*F*U*H := by ring
    _ ≤ (H:ℝ)*H := mul_le_mul_of_nonneg_right g.reserve (Nat.cast_nonneg _)
    _ ≤ V i := by simpa only [sq,Nat.cast_mul] using (Nat.cast_le (α:=ℝ)).mpr (g.funds i)
    _ ≤ (V i:ℝ)*(U*S.growth i z) := le_mul_of_one_le_right (Nat.cast_nonneg _) (g.ideal i z h)
    _ = _ := by ring

theorem pieces (i : Fin 3) :
    (F:ℝ)*H ≤ (1-loss F)*V i*S.growth i w := by
  have l : 1/2 ≤ 1-loss F := by linarith [(Grid.range g.scale).2]
  have e : 2*(F:ℝ)*H ≤ V i*S.growth i w := by
    have t := g.strong_dot i w (by exact ⟨[],by simp⟩)
    linarith only [t, mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) s)
        (Nat.cast_nonneg (α:=ℝ) F)) (Nat.cast_nonneg (α:=ℝ) H)]
  rw [mul_assoc]
  exact le_trans (le_of_eq (by ring : (F:ℝ)*H=1/2*(2*F*H)))
    (mul_le_mul l e (by positivity) (by linarith))

theorem controlled : S.Controlled V (repeated H) w (loss F) (perSplit F s) := by
  have len := (S.policy ℚ).lengths _ _ g.valid
  have hf := g.scale_pos
  have t := Grid.range g.scale
  refine ⟨g.valid,t.1,by linarith [t.2],len.symm ▸ Grid.charged s g.scale,?_,?_,?_,?_⟩
  · exact fun i => lt_of_lt_of_le (by positivity) (g.strong_mass i)
  · intro i
    rw [len]
    unfold loss repeated
    rw [div_mul_eq_mul_div,le_div_iff₀ hf]
    linarith only [g.strong_mass i,hf,mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) hf.le]
  · intro i
    apply Policy.room_of_min (M:=(H:ℝ))
    · exact fun z _ => Nat.cast_le.mpr (S.max_width g.width z i)
    intro z hz
    rw [mul_assoc]
    unfold perSplit
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
    change _ ≤ _ * S.growth i z
    linarith only [g.strong_dot i z hz,
      mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg (α:=ℝ) s) zero_le_one)
        hf.le) (Nat.cast_nonneg (α:=ℝ) H)]
  intro i
  change (H:ℝ) ≤ 2/(F:ℝ)*_
  rw [div_mul_eq_mul_div,le_div_iff₀ hf]
  linarith only [g.pieces i,mul_nonneg hf.le (Nat.cast_nonneg (α:=ℝ) H)]

theorem delivery (L : Box) (hl : ∀ i, 0 < L i) (i : Fin 3) :
    F ≤ S.deliver V (repeated H) L w i := by
  let N := S.tree.count (repeated H) w i
  have n : N ≤ H := (Nat.le_add_left ..).trans (S.tree.contained (repeated H) w i)
  have bound : (F:ℝ)*N ≤ (S.paid V w i:ℝ) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr n) (Nat.cast_nonneg _)).trans
      ((g.pieces i).trans (g.controlled.raw i).1)
  have d : F ≤ S.paid V w i / N := (Nat.le_div_iff_mul_le (g.controlled.positive i)).mpr
    (by exact_mod_cast bound)
  exact d.trans (Nat.le_mul_of_pos_left _ (hl i))

theorem rounded (L : Box) (hl : ∀ i, 0 < L i) :
    S.Rounded V (repeated H) L w
      (fun i => Grid.rounded F (S.deliver V (repeated H) L w i)) (loss F) (perSplit F s) := by
  have t (i) := Grid.bounds (Nat.cast_pos.mp g.scale_pos) (g.delivery L hl i)
  exact ⟨g.controlled,fun i => (t i).1,fun i => (t i).2⟩
end Guard
end Series
end ThinMatmul.Border
