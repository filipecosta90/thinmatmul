import ResidueTrace

/-! Pay for building the ring once per modulus. Every block on that
path uses the same factors and multiplication table. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra Recover.Radix
open Cascade.Compile (Poly)
open SmoothOrders ShortListScale IntegerChoice
open LiveCap.Inventory
variable {m n d L N t : ℕ} {hn : 513 ≤ n} {z : Adaptive} {plain : Bool}

def pageMaximum (f : ℕ → ℕ) (N : ℕ) := (Finset.range (N+1)).sup f

theorem pageMaximum_poly {f g : ℕ → ℕ} (a : Poly f) (b : Poly g) :
    Poly (fun N => pageMaximum f (g N)) := by
  obtain ⟨k,h⟩ := a
  obtain ⟨d,e⟩ := (b.add (Poly.constant 2)).power k
  refine ⟨d,fun N => Finset.sup_le fun j hj => ?_⟩
  have l : j ≤ g N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact (h j).trans ((Nat.pow_le_pow_left (Nat.add_le_add_right l 2) k).trans (e N))

def exportLimit (N : ℕ) :=
  pageMaximum Digits.setupPrice ((8*N)^2456) + 4*(8*N)*(2*(8*N))*readerLimit (8*N)

theorem exportLimit_poly : Poly exportLimit := by
  have linear := (Poly.constant 8).mul Poly.linear
  have per : Poly (fun N => readerLimit (8*N)) := by
    obtain ⟨k,h⟩ := readerLimit_poly
    obtain ⟨j,hj⟩ := (linear.add (Poly.constant 2)).power k
    exact ⟨j,fun N => (h (8*N)).trans (hj N)⟩
  exact (pageMaximum_poly Digits.setup_poly (linear.power 2456)).add
    ((((Poly.constant _).mul linear).mul ((Poly.constant _).mul linear)).mul per)

def bitsFee (v : Option (Recover.Bits.Word × ℕ)) := (v.getD ([],0)).2

def exports (hm : 0 < m) (b : Packed L (Adaptive.traces hn d z) plain) (N : ℕ) :=
  ((Digits.setup m hm).out, emitPath hm hn z (8*N) b.path.built.path)

def exportPrice (hm : 0 < m) (b : Packed L (Adaptive.traces hn d z) plain) (N : ℕ) :=
  let u := exports hm b N
  u.1.2 + (u.2.map bitsFee).sum

theorem exportPrice_le (hm : 0 < m) (b : Packed L (Adaptive.traces hn d z) plain)
    (good : LiveCap.Timed z b.path.built.path) (sm : m ≤ 2^commonBits n)
    (room : 2^(n*d) ≤ 8*N) : exportPrice hm b N ≤ exportLimit N := by
  have nd : n ≤ d := (Nat.le_mul_of_pos_right _ (Population.mesh_size
    (show 257 ≤ n by omega)).1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos _)).trans b.path.built.hd)
  have small := (Recover.digit_sizes hn nd room sm).2.2
  have setup := (Digits.setup m hm).paid.trans
    (Finset.le_sup (f:=Digits.setupPrice) (Finset.mem_range.mpr (Nat.lt_succ_of_le small)))
  let l := emitPath hm hn z (8*N) b.path.built.path
  have v : (l.map bitsFee).sum ≤ l.length * readerLimit (8*N) := by
    refine List.sum_le_length_nsmul _ (readerLimit (8*N)) (fun k hk => ?_) |>.trans ?_
    · obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hk
      obtain ⟨w,f,rfl,e⟩ := fee_ok hm b good sm room mem
      exact e
    rw [List.length_map,smul_eq_mul]
  have dn : n*d ≤ 8*N := Nat.lt_two_pow_self.le.trans room
  have len : l.length ≤ 4*d*(2*n) := (path_length hm hn z _ _).le.trans (length_path hm hn z b.path)
  have h : 0 < n := by omega
  refine Nat.add_le_add setup (v.trans (Nat.mul_le_mul_right _ (len.trans ?_)))
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left d h).trans dn))
    (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right n (h.trans_le nd)).trans dn))

end ThinMatmul.BudgetTransfer.Flat
