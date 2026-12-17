import BorderTelescoping

/-! Finite error bounds for the assigned copies, raw dots, partition
into equal pieces and final rounding. ε is a relative loss, δ is the
error allowance at a single split. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace ThinMatmul.Border

theorem floor_loss {W N : ℕ} {ε : ℝ} (pos : 0 < N) (room : (N:ℝ) ≤ ε*W) :
    (1-ε)*W ≤ (N:ℝ)*(W/N:ℕ) := by
  have h : W ≤ N*(W/N)+N := by
      have := Nat.div_add_mod W N
      have := Nat.mod_lt W pos
      omega
  linarith [show (W:ℝ) ≤ (N:ℝ)*(W/N:ℕ)+N by exact_mod_cast h]

variable {s : ℕ} {S : Series s} {w : List Bool} {V H L Z : Box} {ε δ : ℝ}

namespace Series

structure Controlled (S : Series s) (V H : Box) (w : List Bool) (ε δ : ℝ) : Prop where
  live : w ∈ (S.policy ℚ).paths s
  loss : 0 ≤ ε
  small : ε < 1
  accumulated : w.length * δ ≤ ε
  mass : ∀ i, 0 < (H i:ℝ)*S.tree.mass i w
  count : ∀ i, (w.length:ℝ) ≤ ε*((H i:ℝ)*S.tree.mass i w)
  budget : ∀ i, (S.policy ℚ).Room i δ (V i) w
  fine : ∀ i, (H i:ℝ) ≤ ε*((1-ε)*(V i:ℝ)*S.growth i w)

namespace Controlled
variable (h : S.Controlled V H w ε δ)
include h

theorem assigned (i : Fin 3) :
    (1-ε)*((H i:ℝ)*S.tree.mass i w) ≤ S.tree.count H w i ∧
      (S.tree.count H w i:ℝ) ≤ (1+ε)*((H i:ℝ)*S.tree.mass i w) := by
  obtain ⟨a,b⟩ := abs_le.mp (S.tree.error H w i)
  constructor <;> linarith only [a,b,h.count i]

theorem positive (i : Fin 3) : 0 < S.tree.count H w i :=
  Nat.cast_pos.mp ((mul_pos (sub_pos.mpr h.small) (h.mass i)).trans_le (h.assigned i).1)

theorem raw (i : Fin 3) :
    (1-ε)*(V i:ℝ)*S.growth i w ≤ (S.paid V w i:ℝ) ∧
    (S.paid V w i:ℝ) ≤ (V i:ℝ)*S.growth i w := by
  have lo := (S.policy ℚ).above i V w (h.budget i)
  have hi := (S.policy ℚ).below i V w
  exact ⟨(mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left h.accumulated 1) (Nat.cast_nonneg _))
    ((S.policy ℚ).ideal_pos i w).le).trans lo,hi⟩

theorem small_fraction (i : Fin 3) :
    (S.tree.count H w i:ℝ) ≤ ε*(S.paid V w i:ℝ) := by
  have cap : S.tree.count H w i ≤ H i := by
    have := S.tree.contained H w i
    omega
  exact (Nat.cast_le.mpr cap).trans ((h.fine i).trans
    (mul_le_mul_of_nonneg_left (h.raw i).1 h.loss))

theorem feasible (i : Fin 3) : 0 < S.tree.count H w i ∧ S.tree.count H w i ≤ S.paid V w i :=
  ⟨h.positive i,Nat.cast_le.mp ((h.small_fraction i).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) h.small.le))⟩

theorem quotients (L : Box) (i : Fin 3) :
    (1-ε)^2 * ((L i:ℝ) * V i * S.growth i w) ≤
       (S.tree.count H w i:ℝ) * S.deliver V H L w i ∧
    (S.tree.count H w i:ℝ) * S.deliver V H L w i ≤ (L i:ℝ) * V i * S.growth i w := by
  have pos := h.positive i
  have r := h.raw i
  unfold deliver returns
  simp only [Nat.cast_mul]
  constructor
  · have a := floor_loss pos (h.small_fraction i)
    have b := (mul_le_mul_of_nonneg_left r.1 (sub_nonneg.mpr h.small.le)).trans a
    nlinarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) (L i))]
  · have e := (show (S.tree.count H w i:ℝ)*(S.paid V w i/S.tree.count H w i:ℕ) ≤
        (S.paid V w i:ℝ) by exact_mod_cast Nat.mul_div_le (S.paid V w i) (S.tree.count H w i)).trans r.2
    nlinarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) (L i))]
end Controlled

structure Rounded (S : Series s) (V H L : Box) (w : List Bool) (Z : Box) (ε δ : ℝ)
    : Prop extends S.Controlled V H w ε δ where
  out : ∀ i, (1-ε) * S.deliver V H L w i ≤ (Z i:ℝ)
  cap : ∀ i, Z i ≤ S.deliver V H L w i

namespace Rounded
variable (h : S.Rounded V H L w Z ε δ)
include h

theorem dot (i : Fin 3) :
    (1-ε)^3 * ((L i:ℝ) * V i * S.growth i w) ≤
       (S.tree.count H w i:ℝ) * Z i ∧
    (S.tree.count H w i:ℝ) * Z i ≤ (L i:ℝ) * V i * S.growth i w := by
  obtain ⟨lo,hi⟩ := h.toControlled.quotients L i
  constructor
  · have x := mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr h.small.le)
    have y := mul_le_mul_of_nonneg_left (h.out i) (Nat.cast_nonneg (α:=ℝ) (S.tree.count H w i))
    nlinarith only [x,y]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.cap i)) (Nat.cast_nonneg _)).trans hi

theorem side (i : Fin 3) :
    (1-ε)^3*((L i:ℝ)*V i*S.growth i w) ≤ (1+ε)*(H i:ℝ)*S.tree.mass i w*Z i ∧
    (1-ε)*(H i:ℝ)*S.tree.mass i w*Z i ≤ (L i:ℝ)*V i*S.growth i w := by
  obtain ⟨lo,hi⟩ := h.toControlled.assigned i
  rw [← mul_assoc] at lo hi
  exact ⟨(h.dot i).1.trans (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)),
    (mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg _)).trans (h.dot i).2⟩

end Rounded
end Series
end ThinMatmul.Border
