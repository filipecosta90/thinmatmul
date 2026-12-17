import RouteHeightTest
namespace ThinMatmul.IntegralAlgebra.VectorBranch.Routed
open ReaderSwap PolynomialSplit BinarySplit
open PackedBranch (Job)
open PackedBranch.Parallel hiding Bound
noncomputable section
variable {m n v w N B : ℕ} {s : Bool} {hm : 0 < m} {j : Job}

theorem first (hn : 0 < n) (hr : 0 < j.r) (count : p false n = j.p+1)
    (size : j.b = n*j.r) (w : ℕ) (hp : price false n (limit false n) ≤ 2^B) :
    Heights B (Method.first (K hm) hn hr count size) w := by
  rcases j with ⟨batch,sw,p,a,b,c,r,h⟩
  change b = n*r at size
  subst b
  apply routed _ _ _ _ hp
  · apply firstLift
    change c+a = a1 false n*r
    change ReaderSwap.p false n = p+1 at count
    rw [← count,ReaderSwap.p,Nat.add_mul] at h; omega
  · apply plainRead
    · exact Nat.lt_trans hn (apart hn)
    · change n*r+a ≤ ReaderSwap.p false n*r
      change ReaderSwap.p false n = p+1 at count
      rw [count]; omega
    · unfold limit; omega

theorem second (hn : 0 < n) (hr : 0 < j.r) (count : p true n = j.p+1)
    (size : j.c = n*j.r) (w : ℕ) (hp : price true n (limit true n) ≤ 2^B) :
    Heights B (Method.last (K hm) hn hr count size) w := by
  rcases j with ⟨batch,sw,p,a,b,c,r,h⟩
  change c = n*r at size
  subst c
  apply routed _ _ _ _ hp
  · apply plainIn
    unfold limit; omega
  · apply lastDecode
    change b+a = n*r
    change ReaderSwap.p true n = p+1 at count
    rw [← count,ReaderSwap.p,Nat.add_mul] at h
    change n*r+n*r = b+n*r+a at h; omega

theorem sizePrice (hN : 513 ≤ N) (hp : p s n ≤ N^2) :
    price s n (limit s n) ≤ 2^(N^29) := by
  have hu : n+1 ≤ N^2+1 := by have : n ≤ p s n := Nat.le_add_right ..; omega
  have top : 1 ≤ N^2 := Nat.pow_pos (by omega)
  have a : n+1 ≤ 2*N^2 := by omega
  have d : p s n * 3 ≤ 3*N^2 := by omega
  have e : (n+1)*(p s n*3) ≤ 6*N^4 := (Nat.mul_le_mul a d).trans (by exact le_of_eq (by ring))
  have f : 1 ≤ N^4 := Nat.pow_pos (by omega)
  have g : repair s n 3 ≤ 15*N^4 := by unfold repair; omega
  have k : p s n*repair s n 3 ≤ 15*N^6 :=
    (Nat.mul_le_mul hp g).trans (by exact le_of_eq (by ring))
  have lim : limit s n ≤ 38*N^6 := by
    have := Nat.pow_le_pow_right (show 0 < N by omega) (show 2 ≤ 6 by omega)
    unfold limit
    omega
  have z : price s n (limit s n) ≤ 152*N^10 :=
    (Nat.mul_le_mul (Nat.mul_le_mul a hp) (Nat.add_le_add lim lim)).trans
      (by exact le_of_eq (by ring))
  exact z.trans (((Nat.mul_le_mul_right _ (show 152 ≤ N by omega)).trans
    (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (show 11 ≤ 29 by omega))).trans
      (Nat.lt_two_pow_self (n:=N^29)).le)

end
end ThinMatmul.IntegralAlgebra.VectorBranch.Routed
