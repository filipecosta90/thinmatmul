import ThinMatmul.ReaderPolicyBudget
import ThinMatmul.WindowCacheCost
import ThinMatmul.WideList

/-!
Uniform arithmetic charge for a reader block. The power t and
number B of arrays enter only through the volume B m^t. All
tests, sparse network prefixes and packet overheads contribute
a polynomial in N, independent of the number of arrays.
-/
namespace ThinMatmul.ReaderPolicy.DyadicBlock.Budget
open Lean.Grind BlockVariance
open WindowPower (Table)
universe u
variable {K : Type u} [CommRing K] {N d b k : Nat} (w : Budget K N d b k)

theorem actions_bound (hd : d ≤ N^5) (hk : k ≤ N) :
    d * slots b w.bands ≤ 8*N^8 := by
  have s : slots b w.bands ≤ 8*N*N^2 :=
    Nat.le_trans (slots_short _ _) (Nat.mul_le_mul (Nat.mul_le_mul_left _ w.hr)
      (Nat.le_trans w.short (Nat.pow_le_pow_left hk _)))
  apply Nat.le_trans (Nat.mul_le_mul hd s)
  rw [show 8 = 5+1+2 by decide,Nat.pow_add N (5+1) 2,Nat.pow_succ N 5]
  exact Nat.le_of_eq (by ac_rfl)

theorem prefix_depth (hd : d ≤ N^5) (hk : k ≤ N) :
    (12*d+2)*(parts k w.bands).length + d*slots b w.bands ≤ N^14 := by
  have h := w.hn
  have pos : 0 < N := by omega
  have first : 12*d+2 ≤ 14*N^5 := by have := Nat.pow_pos (n:=5) pos; omega
  have count : (parts k w.bands).length ≤ 2*N := Nat.le_trans w.few_windows (by omega)
  have step := Nat.mul_le_mul first count
  rw [show 14*N^5*(2*N) = 28*N^6 by rw [Nat.pow_succ N 5]; grind] at step
  have lift := Nat.pow_le_pow_right pos (by decide : 6 ≤ 8)
  have top : 64*N^8 ≤ N^14 := by
    rw [show 14 = 6+8 by decide,Nat.pow_add N 6 8]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 6)
  have := w.actions_bound hd hk
  omega

theorem tests_bound (hd : d ≤ N^5) (hk : k ≤ N) :
    (24*d+12)*(parts k w.bands).length + d*slots b w.bands + 1 ≤ N^15 := by
  have h := w.hn
  have pos : 0 < N := by omega
  have first : 24*d+12 ≤ 36*N^5 := by have := Nat.pow_pos (n:=5) pos; omega
  have count : (parts k w.bands).length ≤ 2*N := Nat.le_trans w.few_windows (by omega)
  have step := Nat.mul_le_mul first count
  rw [show 36*N^5*(2*N) = 72*N^6 by rw [Nat.pow_succ N 5]; grind] at step
  have lift := Nat.pow_le_pow_right pos (by decide : 6 ≤ 8)
  have top : 128*N^8 ≤ N^15 := by
    rw [show 15 = 7+8 by decide,Nat.pow_add N 7 8]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 7)
  have := w.actions_bound hd hk
  have : 0 < N^8 := Nat.pow_pos pos
  omega

theorem score_bound (hd : d ≤ N^5) (hk : k ≤ N) :
    N*(d*slots b w.bands+2*d)+1 ≤ N^13 := by
  have h := w.hn
  have pos : 0 < N := by omega
  have lift := Nat.pow_le_pow_right pos (by decide : 5 ≤ 8)
  have a := w.actions_bound hd hk
  have score := Nat.mul_le_mul_left N (show d*slots b w.bands+2*d ≤ 10*N^8 by omega)
  rw [Nat.mul_left_comm,← Nat.pow_succ'] at score
  rw [show Nat.succ 8 = 9 by decide] at score
  have top : 16*N^9 ≤ N^13 := by
    rw [show 13 = 4+9 by decide,Nat.pow_add N 4 9]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 4)
  have : 0 < N^9 := Nat.pow_pos pos
  omega

theorem network_bound {j : Nat} (hn : 2 ≤ N) (hj : j ≤ N^14) :
    Layer.Sparse.work (N^5*N^192) j ≤ N^214 := by
  have pos : 0 < N := by omega
  have first : 3*(N^5*N^192+1) ≤ 6*N^197 := by
    rw [← Nat.pow_add]
    have : 0 < N^(5+192) := Nat.pow_pos pos
    change _ ≤ 6*N^(5+192)
    omega
  have e := Nat.mul_le_mul first hj
  rw [Nat.mul_assoc 6 (N^197) (N^14),← Nat.pow_add N 197 14] at e
  have top : 8*N^(197+14) ≤ N^214 := by
    rw [show 214 = 3+(197+14) by decide,Nat.pow_add N 3]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 3)
  have : 0 < N^(197+14) := Nat.pow_pos pos
  rw [Layer.Sparse.work]
  omega

theorem charge_bound (hd : d ≤ N^5) (hk : k ≤ N) (m t B : Nat) :
    let j := (12*d+2)*(parts k w.bands).length + d*slots b w.bands
    let tests := (24*d+12)*(parts k w.bands).length + d*slots b w.bands + 1
    tests * Table.allowance (N^5*N^192) j m t B * (N*(d*slots b w.bands+2*d)+1) ≤
      B*m^t*N^265 := by
  have c : 2*100*16*2305 ≤ N^23 :=
    Nat.le_trans (by decide : 2*100*16*2305 ≤ 2^23) (Nat.pow_le_pow_left w.hn _)
  have a := Nat.mul_le_mul (Nat.mul_le_mul_right (m^t) (Nat.mul_le_mul_right B c))
    (network_bound w.hn (w.prefix_depth hd hk))
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (w.tests_bound hd hk) a)
    (w.score_bound hd hk))
  rw [show 265 = 15+23+214+13 by decide,Nat.pow_add N (15+23+214) 13,
    Nat.pow_add N (15+23) 214,Nat.pow_add N 15 23]
  exact Nat.le_of_eq (by ac_rfl)

end ThinMatmul.ReaderPolicy.DyadicBlock.Budget

namespace ThinMatmul.WideList.Parameters
variable {N φ q t d B : Nat}

theorem scan_conditions (p : Parameters N φ q t d) (many : q ≤ B) :
    0 < t ∧ d ≤ N^5 ∧ (1 < t → N^2 ≤ 2*d) ∧ t ≤ B := by
  obtain ⟨hn,ht,_⟩ := p.positive
  obtain ⟨_,hd,_,_,tn,large⟩ := p.shapes
  have lo := Nat.mul_le_mul_left t p.pos
  exact ⟨ht,hd,fun h => Nat.le_trans (Nat.pow_le_pow_right hn (by decide : 2 ≤ 5))
    (large h),by omega⟩

end ThinMatmul.WideList.Parameters
