import OrderEuclid

/-! The extended Euclidean coefficients stay polynomial in bit length
even before the final reduction. Each quotient adds at most k+1 bits. -/
namespace ThinMatmul.SmoothOrders.Select
variable {k x y : ℕ}

theorem solve_size (lo : x < 2^k) (hi : y < 2^k) :
    let t := solve x y
    t.a.natAbs ≤ (2^(k+1))^t.calls ∧ t.b.natAbs ≤ (2^(k+1))^t.calls := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    rw [solve]
    split
    · rename_i pos
      have lt := Nat.mod_lt y pos
      let t := solve (y%x) x
      obtain ⟨ha,hb⟩ := ih _ lt (lt.trans lo) lo
      have price := (Nat.div_le_self y x).trans hi.le
      let B := (2^(k+1))^t.calls
      have aux : 1 + y / x ≤ 2^(k+1) := by rw [pow_succ]; omega
      have both : (t.b - ((y/x:ℕ):ℤ)*t.a).natAbs ≤ (2^(k+1))^(t.calls+1) := by
        refine (Int.natAbs_sub_le _ _).trans ?_
        rw [Int.natAbs_mul,Int.natAbs_natCast,pow_succ,mul_comm B]
        have left : B + y/x*B ≤ 2^(k+1)*B := by
          simpa only [Nat.add_mul,one_mul] using Nat.mul_le_mul_right B aux
        exact (Nat.add_le_add hb (Nat.mul_le_mul_left (y/x) ha)).trans left
      exact ⟨both,ha.trans (Nat.pow_le_pow_right (by positivity) (Nat.le_succ _))⟩
    · simp

theorem solve_bits (lo : x < 2^k) (hi : y < 2^k) :
    (solve x y).a.natAbs ≤ 2^((k+1)*(2*k)) ∧
    (solve x y).b.natAbs ≤ 2^((k+1)*(2*k)) := by
  rw [pow_mul]
  obtain ⟨a,b⟩ := solve_size lo hi
  have top := Nat.pow_le_pow_right (show 0 < 2^(k+1) by positivity) (solve_calls y lo)
  exact ⟨a.trans top,b.trans top⟩

end ThinMatmul.SmoothOrders.Select
