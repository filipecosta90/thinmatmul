import IntegralReservations

/-! Euclidean descent with its division count. The first argument
shrinks by at least one binary digit in each pair of recursive calls. -/
namespace ThinMatmul.SmoothOrders.Select
structure Pair where
  g : ℕ
  a : ℤ
  b : ℤ
  calls : ℕ

def solve (x y : ℕ) : Pair :=
  if h : 0 < x then
    let t := solve (y%x) x
    ⟨t.g,t.b - ((y/x:ℕ):ℤ)*t.a,t.a,t.calls+1⟩
  else ⟨y,0,1,0⟩
termination_by x
decreasing_by exact Nat.mod_lt _ h

theorem solve_ok (x y : ℕ) :
    (solve x y).g = Nat.gcd x y ∧
    (x:ℤ)*(solve x y).a + (y:ℤ)*(solve x y).b = (solve x y).g := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    rw [solve]
    split
    · rename_i h
      obtain ⟨eq,c⟩ := ih (y%x) (Nat.mod_lt _ h) x
      refine ⟨eq.trans (Nat.gcd_rec x y).symm,?_⟩
      change (x:ℤ)*((solve (y%x) x).b - ((y/x:ℕ):ℤ)*(solve (y%x) x).a)
        + (y:ℤ)*(solve (y%x) x).a = _
      rw [← c]
      have e := congrArg (fun n : ℕ => (n:ℤ)) (Nat.mod_add_div y x)
      simp only [Nat.cast_add,Nat.cast_mul] at e
      linear_combination -(solve (y%x) x).a * e
    · have : x = 0 := by omega
      simp [this]

private theorem half (x y : ℕ) (h : 0 < x) : 2*(x % (y%x)) < x ∨ y%x = 0 := by
  by_cases hz : y%x = 0
  · exact .inr hz
  left
  have a := Nat.mod_lt x (show 0 < y%x by omega)
  have b := Nat.mod_lt y h
  have d := Nat.mod_add_div x (y%x)
  have div : 0 < x / (y%x) := Nat.div_pos b.le (by omega)
  have e := Nat.le_mul_of_pos_right (y%x) div
  omega

theorem solve_calls {k x : ℕ} (y : ℕ) (small : x < 2^k) : (solve x y).calls ≤ 2*k := by
  induction k generalizing x y with
  | zero =>
    have : x = 0 := by simpa using small
    rw [solve];simp [this]
  | succ k ih =>
    rw [solve]
    split
    · rename_i p
      rw [solve]
      split
      · rename_i hp
        have less := (half x y p).resolve_right (by omega)
        rw [pow_succ] at small
        have := ih (y%x) (x := x%(y%x)) (by omega)
        simp only
        omega
      · simp;omega
    · simp

end ThinMatmul.SmoothOrders.Select
