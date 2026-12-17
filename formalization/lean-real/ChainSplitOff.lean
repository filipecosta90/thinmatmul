import ChainSplitBits

/-! Integral bounds on the two off-diagonal blocks and the two
diagonal blocks in the u-fold residue reader. -/
namespace ThinMatmul.ChainRows.Prefix.Machine.Edge.SplitHeight
open IntegralAlgebra ReaderSwap ReaderResidue
open SmoothOrders (orders)
variable {m n d h a b t N : ℕ} {s : Bool}

def Bit (x : E m) : Prop := x = 0 ∨ x = 1

theorem Bit.small {x : E m} (hx : Bit x) : H 1 x := by
  rcases hx with rfl | rfl
  · exact Height.zero _ _
  · exact fun i => tower_one m i

theorem Bit.mul {x y : E m} (hx : Bit x) (hy : H a y) : H a (x*y) := by
  rcases hx with rfl | rfl
  · rw [Lean.Grind.Semiring.zero_mul]; exact Height.zero _ _
  · rw [Lean.Grind.Semiring.one_mul]; exact hy

theorem sizes (s : Bool) (big : 513 ≤ N) (sm : n+1 ≤ 2*N) :
    6 ≤ N^6 ∧ (p s n*repair s n 1+p s n*repair s n 1) ≤ N^6 ∧
    n+1 ≤ N^6 ∧ p s n*2 ≤ N^6 ∧ a1 s n*((n+1)*(p s n*3)) ≤ N^6 := by
  have h : p s n ≤ 4*N := by unfold p; have := rows s n; omega
  have hg : 1 ≤ N := by omega
  have h1 : N ≤ N^2 := by simpa using Nat.pow_le_pow_right hg (show 1 ≤ 2 by decide)
  have h2 : N^2 ≤ N^3 := Nat.pow_le_pow_right hg (by decide)
  have h6 : 200*N^3 ≤ N^6 := by
    rw [show 6 = 3+3 by decide,pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  have r : repair s n 1 ≤ 17*N^2 := by
    have z := Nat.mul_le_mul sm h
    rw [show 2*N*(4*N) = 8*N^2 by ring] at z
    unfold repair
    rw [Nat.mul_one]
    omega
  have t := Nat.mul_le_mul h r
  rw [show 4*N*(17*N^2) = 68*N^3 by ring] at t
  have u := Nat.mul_le_mul ((rows s n).trans sm)
    (Nat.mul_le_mul sm (Nat.mul_le_mul_right 3 h))
  rw [show 2*N*(2*N*(4*N*3)) = 48*N^3 by ring] at u
  omega

theorem offH (big : 513 ≤ N) (sm : n+1 ≤ 2*N) (hn : 0 < n)
    (x : Local s s n → E m) (hx : ∀ i, Bit (x i)) (z : Local s (!s) n) :
    H (N^6) (off hn s x z) := by
  cases s with
  | false =>
    have hf (i j k) : H 1 ((ordinaryInput x).val i j k) := by
      unfold ordinaryInput
      dsimp
      split
      · exact (hx _).small
      exact Height.zero _ _
    exact (synthesisH hf _ _).weaken (by have := (sizes false big sm).1; omega)
  | true =>
    let y := ordinaryUnit (E m) hn z
    have hu (i k) : H 1 (y.1.val i k) := by
      apply Bit.small
      unfold y ordinaryUnit
      dsimp
      split <;> simp [Bit]
    have hp (i k) : H 3 (pack y.1.val y.2 i k) :=
      (hu i k).add (dirs (a:=1) (x:=y.2) (fun _ => Height.zero _ _) i k)
    change H _ (exchangeFunctional x (quotient (pack y.1.val y.2)))
    unfold exchangeFunctional
    refine Height.weaken (Height.sum _ _ (a:=(n+1)*(p true n*3)) ?_) ?_
    · intro i
      refine Height.weaken (Height.sum _ _ (a:=p true n*3) ?_) ?_
      · exact fun k => (hx _).mul (quot hp _)
      rw [List.length_finRange]
    · rw [List.length_finRange]
      exact (sizes true big sm).2.2.2.2

end ThinMatmul.ChainRows.Prefix.Machine.Edge.SplitHeight
