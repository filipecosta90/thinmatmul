import MeshOne
import MeshJoint
import MeshRoom

/-! The layout budget counts all ranks of each individual job, not
just the rank used to compute the common output array. The bound
depends on the number of jobs and roots. It requires no enumeration
of the functions from the roots to themselves. -/
set_option autoImplicit false
set_option maxRecDepth 4700
set_option maxHeartbeats 820000
namespace ThinMatmul.Aspect.Mesh
open Scale ShortListScale PackedBranch PackedHistory
open LiveCap.Computed
open Cascade.Compile (Poly sum_bounded)
variable {n C A d s : ℕ} {z : Size}

namespace Matching

def sweep (s : ℕ) :=
  (16*s+6)*(2*s+1)^2 + s*s + 64*(s+1)^4

def extent (b : PackedHistory.Batch) := (Unrank.rise b.s b.k).value

theorem extent_eq (b : PackedHistory.Batch) : extent b = b.M := Unrank.rise_eq ..

/-- Initial placement, rank-zero array, every ordered leaf, and a
pool word using the same rank-zero labels. -/
def per (s : ℕ) (b : PackedHistory.Batch) := (extent b + 4)*sweep s

def group (s : ℕ) (l : List PackedHistory.Batch) :=
  sweep s + (l.map (per s)).sum

def sum (s : ℕ) (ts : SingleRun.Lists) :=
  (ts.map (group s)).sum

def ceiling (f : ℕ) :=
  4*f*(sweep f + 24*f*f*((f+4)*sweep f))

theorem polynomial : Poly ceiling := by
  have h := Poly.linear
  have e : Poly sweep := by
    unfold sweep
    repeat' first | apply Poly.add | apply Poly.mul | apply Poly.power | apply Poly.constant | exact h
  exact ((Poly.constant 4).mul h).mul (e.add ((((Poly.constant 24).mul h).mul h).mul
    ((h.add (Poly.constant 4)).mul e)))

theorem mono {a b : ℕ} (h : a≤b) : sweep a ≤ sweep b := by unfold sweep; gcongr

theorem bound (u : Itinerary z C A n d) (hn : 513≤n) (hd : Φ n≤d) :
    sum (2*d) (Loan.trace u.ts) ≤ ceiling (fuel C n d) := by
  let f := fuel C n d
  have p := room u hn hd
  have count : 2^(2*d) ≤ f := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 2*d ≤ 3000*d)).trans p.exp_le
  have top : 2*d ≤ f := Nat.lt_two_pow_self.le.trans count
  have rank : ∀ l ∈ Loan.trace u.ts, ∀ i ∈ l, extent i ≤ f := by
    intro l hl i hi
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
    obtain ⟨l,hl,h⟩ := List.mem_flatMap.mp hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact (extent_eq _).le.trans ((PackedHistory.bin_le _ _).trans
      ((Nat.pow_le_pow_right (by decide : 0<2) (u.jobs t ht l hl j hj).2).trans count))
  have ell : Population.ell n ≤ f := ((BudgetTransfer.phi_bounds hn).2.1.trans hd).trans p.d_le
  refine le_trans (sum_bounded _ _ ?_) (Nat.mul_le_mul_right _
    (u.groups.trans (Nat.mul_le_mul_left 4 p.d_le)))
  intro l hl
  refine Nat.add_le_add (mono top) (le_trans (sum_bounded _ _ ?_)
    (Nat.mul_le_mul_right _ ((u.brief l hl).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 24 p.n_le) ell))))
  intro i hi
  exact Nat.mul_le_mul (Nat.add_le_add_right (rank l hl i hi) 4) (mono top)
end Matching

def layoutFee (u : Itinerary z C A n d) (_hn : 513≤n) (_hd : Φ n≤d) :=
  Matching.sum (2*d) (Loan.trace u.ts) * (n+2*d+16)^2

theorem layoutFee_poly : ∃ k : ℕ, ∀ {z : Size} {C A n d : ℕ} (u : Itinerary z C A n d)
    (hn : 513 ≤ n) (hd : Φ n ≤ d), layoutFee u hn hd ≤ (fuel C n d + 2)^k := by
  have h := Poly.linear
  have w := ((h.add ((Poly.constant 2).mul h)).add (Poly.constant 16)).power 2
  obtain ⟨k,g⟩ := Matching.polynomial.mul w
  refine ⟨k,?_⟩
  intro z C A n d u hn hd
  have p := room u hn hd
  exact (Nat.mul_le_mul (Matching.bound u hn hd) (Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.add_le_add p.n_le (Nat.mul_le_mul_left 2 p.d_le)) 16) 2)).trans (g _)

end ThinMatmul.Aspect.Mesh
