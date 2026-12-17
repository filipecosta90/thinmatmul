import BorderStage
import Mathlib.Tactic.Linarith

/-! Charge the floor loss at each split against the ideal entering
width, which avoids a bootstrap assumption on the actual trajectory. -/
set_option autoImplicit false
set_option maxHeartbeats 990000
noncomputable section
namespace ThinMatmul.Border
universe u

namespace Policy
variable {K : Type u} (P : Policy K) (i : Fin 3)
variable {V : Box} {A e δ : ℝ}

def prefixAt (P : Policy K) : List Bool → Policy K
  | [] => P
  | b::w => (P.child b).prefixAt w

def width := match P.task [] with
  | none => 0
  | some m => if i = (P.tree []).held then m.p+1 else 0

def multiple (b : Bool) := match P.task [] with
  | none => 1
  | some m => if i = (P.tree []).held then (if b then 1 else m.p+2) else 1

def factor (b : Bool) : ℝ := (P.multiple i b:ℝ) / (max (P.width i) 1:ℕ)

def ideal (P : Policy K) (i : Fin 3) : List Bool → ℝ
  | [] => 1
  | b::w => P.factor i b * (P.child b).ideal i w

theorem factor_pos (b : Bool) : 0 < P.factor i b := by
  have pos : 0 < P.multiple i b := by
    unfold multiple
    split
    · decide
    · split
      · cases b <;> simp
      · decide
  unfold factor
  positivity

theorem ideal_pos (w : List Bool) : 0 < P.ideal i w := by
  induction w generalizing P with
  | nil => exact zero_lt_one
  | cons b w ih => exact mul_pos (P.factor_pos i b) (ih _)

theorem one_floor (V : Box) (b : Bool) :
    ((V i:ℝ) - P.width i) * P.factor i b ≤ (P.advance V b i:ℝ) ∧
      (P.advance V b i:ℝ) ≤ V i * P.factor i b := by
  unfold advance factor multiple width
  cases h : P.task [] with
  | none => simp
  | some m =>
    by_cases he : i = (P.tree []).held
    · simp only [he,Node.paid,ite_true,Nat.max_eq_left (by omega : 1 ≤ m.p+1),Nat.cast_mul]
      let v := V (P.tree []).held
      let p := m.p+1
      let a := if b then 1 else m.p+2
      have lo : (p:ℝ)*(v/p:ℕ) + p ≥ v := by
        have := Nat.div_add_mod v p
        have := Nat.mod_lt v (by unfold p;omega : 0 < p)
        exact_mod_cast (by omega : p*(v/p) + p ≥ v)
      have hi : (p:ℝ)*(v/p:ℕ) ≤ v := by exact_mod_cast Nat.mul_div_le v p
      have pos : (0:ℝ) < p := by unfold p;positivity
      change ((v:ℝ)-p)*(a/p) ≤ (a:ℝ)*(v/p:ℕ) ∧ (a:ℝ)*(v/p:ℕ) ≤ (v:ℝ)*(a/p)
      rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ pos,le_div_iff₀ pos]
      exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) a)],
        by nlinarith only [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) a)]⟩
    simp [Node.paid,he]

theorem below (V : Box) (w : List Bool) :
    (P.raw V w i:ℝ) ≤ V i * P.ideal i w := by
  induction w generalizing P V with
  | nil => simp [raw,ideal]
  | cons b w ih =>
    rw [raw,ideal,← mul_assoc]
    exact (ih _ _).trans (mul_le_mul_of_nonneg_right (P.one_floor i V b).2
      ((P.child b).ideal_pos i w).le)

def Room (δ A : ℝ) (w : List Bool) :=
  ∀ z : List Bool, z <+: w → ((P.prefixAt z).width i:ℝ) ≤ δ*A*P.ideal i z

theorem prefix_step (w : List Bool) (b : Bool) (h : P.Room i δ A (b::w)) :
    (P.child b).Room i δ (A*P.factor i b) w := by
  intro z hz
  have e := h (b::z) (by
    obtain ⟨l,rfl⟩ := hz
    exact ⟨l,rfl⟩)
  simpa only [prefixAt,ideal,mul_assoc] using e

theorem follow (w : List Bool) (h : P.Room i δ A w)
    (start : (1-e)*A ≤ V i) :
    (1-e-w.length*δ)*A*P.ideal i w ≤ (P.raw V w i:ℝ) := by
  induction w generalizing P V A e with
  | nil => simpa [raw,ideal] using start
  | cons b w ih =>
    have can : (P.width i : ℝ) ≤ δ*A := by
      simpa [prefixAt,ideal] using h [] List.nil_prefix
    have first : (1-(e+δ))*(A*P.factor i b) ≤ (P.advance V b i:ℝ) := by
      rw [← mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (P.factor_pos i b).le) (P.one_floor i V b).1
      linarith only [can,start]
    have h' := ih _ (P.prefix_step i w b h) first
    rw [raw,ideal,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact le_trans (le_of_eq (by ring)) h'

theorem above (V : Box) (w : List Bool) (h : P.Room i δ (V i) w) :
    (1-w.length*δ)*(V i:ℝ)*P.ideal i w ≤ (P.raw V w i:ℝ) := by
  simpa only [sub_zero] using P.follow i w h (e:=0) (V:=V) (by simp)

theorem room_of_min {M : ℝ} (w : List Bool)
    (bound : ∀ z, z <+: w → ((P.prefixAt z).width i:ℝ) ≤ M)
    (valid : ∀ z, z <+: w → M ≤ δ*A*P.ideal i z) : P.Room i δ A w :=
  fun z hz => (bound z hz).trans (valid z hz)

end Policy
end ThinMatmul.Border
