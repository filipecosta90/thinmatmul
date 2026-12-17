import RamGapBase

/-! Track constants through rounding, tensor powers, tuple arithmetic,
and the field and signed-integer interpreters. -/
set_option autoImplicit false
namespace ThinMatmul.WordRAM.Gap
open Real Cascade
noncomputable section

def amount (R : ℝ) (t : ℕ) (ε : ℝ) : ℕ :=
  factorCost R (ε/4) + 2*⌈(2:ℝ)^(cutoff t * penalty ε)⌉₊

def Controlled (f : ℝ → ℕ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ ε, 0 < ε → ε ≤ 1 → (f ε:ℝ) ≤ (2:ℝ)^(B*penalty ε)

namespace Controlled
variable {f g : ℝ → ℕ} {R : ℝ}

theorem fixed (n : ℕ) : Controlled (fun _ => n) := by
  refine ⟨n,by positivity,fun ε p h => ?_⟩
  have e : (n:ℝ) ≤ (2:ℝ)^(n:ℝ) := by
    rw [rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  exact e.trans (rpow_le_rpow_of_exponent_le (by norm_num)
    (le_mul_of_one_le_right (by positivity) (penalty_one p h)))

theorem add (x : Controlled f) (y : Controlled g) : Controlled (fun ε => f ε + g ε) := by
  obtain ⟨u,hx,x⟩ := x
  obtain ⟨v,hy,y⟩ := y
  refine ⟨u+v+1,by positivity,fun ε p h => ?_⟩
  have q := penalty_one p h
  let w := (2:ℝ)^((u+v)*penalty ε)
  have wx : (f ε:ℝ) ≤ w := (x ε p h).trans (rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)))
  have wy : (g ε:ℝ) ≤ w := (y ε p h).trans (rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)))
  rw [Nat.cast_add]
  refine (add_le_add wx wy).trans ?_
  rw [← two_mul,show 2*w = (2:ℝ)^(1+(u+v)*penalty ε) by rw [rpow_add (by norm_num),rpow_one]]
  exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem mul (x : Controlled f) (y : Controlled g) : Controlled (fun ε => f ε * g ε) := by
  obtain ⟨u,hx,x⟩ := x
  obtain ⟨v,hy,y⟩ := y
  refine ⟨u+v,by positivity,fun ε p h => ?_⟩
  rw [Nat.cast_mul,add_mul,rpow_add (by norm_num)]
  exact mul_le_mul (x ε p h) (y ε p h) (by positivity) (by positivity)

theorem pow (x : Controlled f) (t : ℕ) : Controlled (fun ε => (f ε)^t) := by
  induction t with
  | zero => simpa only [pow_zero] using fixed 1
  | succ t ih => simpa only [pow_succ] using ih.mul x

theorem rounded (hR : 0 ≤ R) {u : ℝ → ℝ}
    (bill : ∀ ε, 0 < ε → ε ≤ 1 → u ε ≤ R*penalty ε) :
    Controlled (fun ε => ⌈(2:ℝ)^(u ε)⌉₊) := by
  refine ⟨1+R,by positivity,fun ε p h => ?_⟩
  have q := penalty_one p h
  have v : 1 ≤ (2:ℝ)^(R*penalty ε) :=
    one_le_rpow (by norm_num) (mul_nonneg hR (by linarith))
  have w := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (bill ε p h)
  have e := Nat.ceil_lt_add_one (by positivity : 0 ≤ (2:ℝ)^(u ε))
  refine le_trans ?_ (rpow_le_rpow_of_exponent_le (by norm_num)
    (show 1+R*penalty ε ≤ (1+R)*penalty ε by linarith))
  rw [rpow_add (by norm_num),rpow_one]
  linarith

theorem budget (hR : 1 ≤ R) (t : ℕ) : Controlled (amount R t) := by
  have h : Controlled (fun ε => ⌈(2:ℝ)^(R * penalty (ε/4))⌉₊) := by
    apply rounded (show 0 ≤ R*24 by linarith)
    intro ε p h
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (factor p h).2.2 (by linarith)
  have k : Controlled (fun ε => ⌈(2:ℝ)^(cutoff t*penalty ε)⌉₊) :=
    rounded (show 0 ≤ cutoff t by unfold cutoff; positivity) (fun _ _ _ => le_rfl)
  exact ((fixed 1).add ((fixed 3).mul h)).add ((fixed 2).mul k)

theorem root (x : Controlled f) (t C Z : ℕ) :
    Controlled (fun ε => rootRate t C (f ε) Z) :=
  (fixed _).add ((fixed _).mul ((fixed _).mul (((fixed 4).mul x).pow t)))

theorem field (x : Controlled f) (C : ℕ) :
    Controlled (fun ε => Monic.rateField C (f ε)) :=
  x.add (fixed _)

theorem word (x : Controlled f) (R A b : ℝ) (C : ℕ) :
    Controlled (fun ε => wordScale R A b C (f ε)) :=
  ((fixed _).add (x.add (fixed 1024))).add (fixed _)

theorem time (x : Controlled f) (r : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε, 0 < ε → ε ≤ 1 → r*(f ε:ℝ) ≤ (2:ℝ)^(B*penalty ε) := by
  obtain ⟨u,hu,h⟩ := (fixed ⌈r⌉₊).mul x
  refine ⟨u,hu,fun ε p q => ?_⟩
  apply le_trans _ (h ε p q)
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil r) (by positivity)

end Controlled
end
end ThinMatmul.WordRAM.Gap
