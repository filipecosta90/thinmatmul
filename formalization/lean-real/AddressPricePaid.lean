import AddressPriceRows
import WindowSelectPath
import ResiduePaid

/-! Price the actual vector of layout instructions on every page and prime.
Each block uses the lengths stored on its own checked address tape. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 6500
namespace ThinMatmul.BudgetTransfer.Flat
open LiveCap Inventory
open Cascade.Compile (Poly)
open SmoothOrders ShortListScale IntegerChoice

def addressLimit (N : ℕ) := 4*(8*N)*(2*(8*N))*Address.price (8*N)

theorem addressLimit_poly : Poly addressLimit := by
  have t := (Poly.constant 8).mul Poly.linear
  have per : Poly (fun N => Address.price (8*N)) := by
    obtain ⟨k,h⟩ := Address.price_poly
    obtain ⟨j,hj⟩ := (t.add (Poly.constant 2)).power k
    exact ⟨j,fun N => (h (8*N)).trans (hj N)⟩
  exact (((Poly.constant _).mul t).mul ((Poly.constant _).mul t)).mul per

variable {n N L t m d : ℕ} {hn : 513 ≤ n} {z : Adaptive} {plain : Bool}
  (hm : 0 < m) (b : Packed L (Adaptive.traces hn d z) plain)

def addressPrice (N : ℕ) (v : Slip) :=
  Address.traffic (Address.limit N) v.run.1.2.2.2

def addressTotal (N : ℕ) :=
  ((logPath hm hn z b.path.built.path).map (addressPrice (8*N))).sum

theorem address_block (good : Timed z b.path.built.path) (room : 2^(n*d) ≤ N)
    (v : Slip) (mem : v ∈ logPath hm hn z b.path.built.path) :
    Address.ProgrammedFile (Address.limit N) v.run.1.2.2.2 ∧
    addressPrice N v ≤ Address.price N := by
  rw [← Meter.path_eq] at mem
  obtain ⟨val,hit,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,_,_,_,g,seen,here⟩ := Meter.path_hit hm hn z _ hit
  obtain ⟨_,_,_,_,_,q,ok,_,_,whereat,rfl⟩ := Meter.group_hit hm hn z g here
  obtain ⟨u,_,_,mark⟩ := timed_site b good seen whereat
  obtain ⟨f,_,_,forms,_,cap,eq⟩ := Address.ticket hm u mark ok room
  unfold addressPrice
  rw [Meter.measured_eq,eq]
  exact ⟨forms,cap⟩

theorem address_path_charge (good : Timed z b.path.built.path) (room : 2^(n*d) ≤ 8*N) :
    addressTotal hm b N ≤ addressLimit N := by
  let l := logPath hm hn z b.path.built.path
  have total : (l.map (addressPrice (8*N))).sum ≤ l.length * Address.price (8*N) := by
    refine List.sum_le_length_nsmul _ (Address.price (8*N)) (fun k hk => ?_) |>.trans ?_
    · obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hk
      exact (address_block hm b good room _ mem).2
    rw [List.length_map,smul_eq_mul]
  have dn : n*d ≤ 8*N := Nat.lt_two_pow_self.le.trans room
  have h : 0 < n := by omega
  have hd : 0 < d := (Nat.mul_pos (Nat.mul_pos h (Nat.two_pow_pos _))
    (Population.ell_pos n)).trans_le b.path.built.hd
  refine total.trans (Nat.mul_le_mul_right _ ((length_path hm hn z b.path).trans ?_))
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left d h).trans dn))
    (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right n hd).trans dn))

namespace Paid
variable (h : Paid n t L) (hl : 184921 ≤ L)
  (j : Aspect n t) (a : PageIndex n N) (i : choices n)

def addressBill :=
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let g := h.job j.val j.property _ hd hu
  let b := route hl hd hu g
  let R := reserve hd hu (script h.large (depth a) j.val) h.large i
  addressTotal R.1 b N

theorem addressBill_le : h.addressBill hl j a i ≤ addressLimit N := by
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let g := h.job j.val j.property _ hd hu
  let b := route hl hd hu g
  let R := reserve hd hu (script h.large (depth a) j.val) h.large i
  exact address_path_charge R.1 b (route_timed hl hd hu g) (page_budget h.large a)

end Paid
end ThinMatmul.BudgetTransfer.Flat
