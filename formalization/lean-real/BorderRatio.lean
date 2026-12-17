import BorderGuard

/-! The usual asymmetric convolution lengths. They retain a
1−O(1/F) share of area while leaving at least a constant times
1/F² of the multiplicities. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ThinMatmul.Border
variable {F H I : ℕ}
namespace Grid

def span (F H : ℕ) : Box := fun i => if i = 0 then H/F else F*H

theorem span_pos (hf : 4 ≤ F) (hh : F ≤ H) (i : Fin 3) : 0 < span F H i := by
  unfold span
  split
  · exact Nat.div_pos hh (by omega)
  · exact Nat.mul_pos (by omega) (by omega)

def capacity (F H : ℕ) := volume (order (repeated H) (span F H))
def room (F H I : ℕ) := F*capacity F H ≤ I

theorem cap_pos (hf : 4 ≤ F) (hh : F ≤ H) : 0 < capacity F H :=
  bundle_pos _ _ (fun _ => by unfold repeated;omega) (span_pos hf hh)

theorem paid (hf : 4 ≤ F) (h : room F H I) :
    bundleSize (repeated H) (span F H) ≤ loss F * I := by
  change (capacity F H:ℝ) ≤ 2/(F:ℝ)*I
  rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast (show 0 < F by omega))]
  have eq : (F:ℝ)*capacity F H ≤ I := by exact_mod_cast (show F*capacity F H ≤ I from h)
  linarith

private theorem ratio_one {P A : ℕ} (hf : 4 ≤ F) (h : F*P ≤ (F+1)*A) :
    (1-loss F)*P ≤ (A:ℝ) := by
  have a : (0:ℝ) < F := by exact_mod_cast (show 0 < F by omega)
  have b : (F:ℝ)*P ≤ ((F:ℝ)+1)*A := by exact_mod_cast h
  by_cases big : A ≤ P
  · have e : (A:ℝ) ≤ P := by exact_mod_cast big
    unfold loss
    field_simp
    linarith only [e,b,Nat.cast_nonneg (α:=ℝ) P]
  exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self _ (range hf).1)).trans
    (Nat.cast_le.mpr (by omega))

theorem fraction (hf : 4 ≤ F) :
    (1-loss F)^3 * (capacity F H:ℝ) ≤ effective (repeated H) (span F H) := by
  let P := order (repeated H) (span F H)
  have a : (1-loss F)*(P 0:ℝ) ≤ H := by
    apply ratio_one hf
    change F*(H+H/F-1) ≤ (F+1)*H
    refine (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans ?_
    rw [Nat.mul_add,Nat.add_mul,one_mul]
    exact Nat.add_le_add_left (Nat.mul_div_le _ _) _
  have b (i : Fin 3) (ne : i ≠ 0) : (1-loss F)*(P i:ℝ) ≤ span F H i := by
    apply ratio_one hf
    simp only [P,order,span,repeated,ne,ite_false]
    refine (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans ?_
    rw [Nat.mul_add,Nat.add_mul,one_mul,Nat.add_comm]
  have u : 0 ≤ 1-loss F := by linarith [(range hf).2]
  have q := mul_le_mul (mul_le_mul a (b 1 (by decide)) (by positivity) (by positivity))
    (b 2 (by decide)) (by positivity) (by positivity)
  change (1-loss F)^3 * (volume P:ℝ) ≤ (H:ℝ)*span F H 1*span F H 2
  rw [volume,Nat.cast_mul,Nat.cast_mul]
  exact le_trans (le_of_eq (by ring)) q

theorem split_factor (F H : ℕ) :
    effective (repeated H) (span F H) = (F:ℝ)^2 * volume (repeated H) := by
  change (H:ℝ)*(↑(F*H):ℝ)*(↑(F*H):ℝ) = _ * (↑(H*H*H):ℝ)
  simp only [Nat.cast_mul]
  ring

theorem below (hf : 4 ≤ F) (hh : F ≤ H) :
    effective (repeated H) (span F H) ≤ (capacity F H:ℝ) :=
  bundle_rate _ _ (fun i => by unfold repeated;omega) (span_pos hf hh)

end Grid
namespace Series.Guard
open Grid
variable {s : ℕ} {S : Series s} {V : Box} {w : List Bool} {U : ℝ}
variable (g : S.Guard V w F H U) (height : F ≤ H) (supply : room F H I)
include g height supply

theorem bundled :
    (1-loss F)^7 * (I:ℝ) * S.prob w ≤
      (F:ℝ)^2 * S.share (repeated H) (Grid.span F H) I w := by
  have p := g.scale
  have small : 0 ≤ 1-loss F := by linarith [(Grid.range p).2]
  have h := (g.controlled.copies (cap_pos p height) (Grid.paid p supply)).1
  have z := fraction (H:=H) p
  rw [split_factor] at z
  have x := mul_le_mul_of_nonneg_right z (show 0 ≤ (1-loss F)^4 * I * S.prob w by
    have := S.positive_probability w;positivity)
  have y := mul_le_mul_of_nonneg_left h (sq_nonneg (F:ℝ))
  change _ ≤ (F:ℝ)^2*((capacity F H:ℝ)*_) at y
  have a : (0:ℝ) < capacity F H := by exact_mod_cast cap_pos p height
  apply le_of_mul_le_mul_left _ a
  exact le_trans (le_of_eq (by ring)) (x.trans (le_trans (le_of_eq (by ring))
    (y.trans (le_of_eq (by ring)))))

theorem estimates (law : S.Prescribed) :
    let Hs := repeated H
    let L := Grid.span F H
    let Z := fun i => Grid.rounded F (S.deliver V Hs L w i)
    (1-loss F)^11 * S.beforeArea V I * S.prob w ≤ S.afterArea Hs L I w Z ∧
    S.afterArea Hs L I w Z ≤ (1+loss F) * S.beforeArea V I * S.prob w := by
  intro Hs L Z
  have p := g.scale
  have small : 0 ≤ 1-loss F := by linarith [(Grid.range p).2]
  have eps := (Grid.range p).1
  have h := g.rounded L (Grid.span_pos p height)
  obtain ⟨lo,hi⟩ := h.area law (cap_pos p height) (Grid.paid p supply)
  have a : (0:ℝ) < capacity F H := by exact_mod_cast cap_pos p height
  have b : 0 ≤ S.beforeArea V I := by unfold beforeArea;positivity
  have q := S.positive_probability w
  change _ ≤ (capacity F H:ℝ)*_ at lo
  change (capacity F H:ℝ)*_ ≤ _ at hi
  constructor
  · apply le_of_mul_le_mul_left _ a
    have e := mul_le_mul_of_nonneg_right (fraction (H:=H) p)
      (by positivity : 0 ≤ (1-loss F)^8*S.beforeArea V I*S.prob w)
    refine le_trans (le_of_eq ?_) (e.trans (le_trans (le_of_eq ?_) lo)) <;> ring!
  apply le_of_mul_le_mul_left _ a
  have e := mul_le_mul_of_nonneg_right (below p height)
    (by positivity : 0 ≤ (1+loss F)*S.beforeArea V I*S.prob w)
  refine hi.trans (le_trans (le_of_eq ?_) (e.trans (le_of_eq ?_))) <;> ring!
end Series.Guard
end ThinMatmul.Border
