import BorderPairBudget

/-! Capacity of the grid used within one group. -/
set_option autoImplicit false
namespace ThinMatmul.Border.Global
variable {F : ℕ}

theorem raw_capacity (hf : 0<F) (H : ℕ) : Grid.capacity F H ≤ (2*F*H)^3 := by
  have a := Nat.le_mul_of_pos_left H hf
  have b := Nat.div_le_self H F
  have e (i : Fin 3) : order (repeated H) (Grid.span F H) i ≤ 2*F*H := by
    rw [Nat.mul_assoc]
    unfold order repeated Grid.span
    split <;> omega
  rw [show (2*F*H)^3=(2*F*H)*(2*F*H)*(2*F*H) by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul (e 0) (e 1)) (e 2)

end ThinMatmul.Border.Global
