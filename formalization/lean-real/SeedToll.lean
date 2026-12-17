import SeedLedger

/-! Sum the ledger over the three runs on a retained page. The first
charge is for storing the selected clock path. A write and a replay
of every coordinate tape are charged separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5600
namespace ThinMatmul.BudgetTransfer.Flat
open LiveCap.Inventory
open Cascade.Compile (Poly)
open SmoothOrders ShortListScale IntegerChoice
open SingleRun (Three)
open PackedFourier (trace)
open Population (r ell)
variable {n N L t m d μ : ℕ} {a : Three n d μ}

def pathLimit (N : ℕ) := 4*(8*N)*(2*(8*N))*blockLimit (8*N)

theorem pathLimit_poly : Poly pathLimit := by
  have linear := (Cascade.Compile.Poly.constant 8).mul Cascade.Compile.Poly.linear
  have per : Poly (fun N => blockLimit (8*N)) := by
    obtain ⟨k,h⟩ := blockLimit_poly
    obtain ⟨j,hj⟩ := (linear.add (Cascade.Compile.Poly.constant 2)).power k
    exact ⟨j,fun N => (h (8*N)).trans (hj N)⟩
  exact (((Cascade.Compile.Poly.constant _).mul linear).mul
    ((Cascade.Compile.Poly.constant _).mul linear)).mul per

theorem length_path (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive) (v : ClockPlan.Realization a) :
    (logPath hm hn z v.built.path).length ≤ 4*d*(2*n) := by
  rw [(log_sizes ..).1]
  let ts := v.ts ++ v.us ++ v.vs
  have ge : 257 ≤ n := by omega
  have eq : trace ts = a.lists := v.matchJobs.trace
  have cost := SingleRun.three_counts a ge v.built.hm v.built.hd v.built.hu
  have len : ts.length ≤ 4*d := by
    simpa only [← eq,trace,List.length_map] using cost.2.2.2
  change (ts.map (fun t => t.blocks.length)).sum ≤ _
  refine List.sum_le_length_nsmul _ (2*n) (fun k hk => ?_) |>.trans ?_
  · obtain ⟨t,mem,rfl⟩ := List.mem_map.mp hk
    exact (Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans
      ((v.matchJobs.short mem).trans (Nat.mul_le_mul_left _ (Population.mesh_size ge).2.1))
  rw [List.length_map,smul_eq_mul]
  exact Nat.mul_le_mul_right _ len

variable {hn : 513 ≤ n} {z : Adaptive} {plain : Bool}
theorem path_charge (b : Packed L (Adaptive.traces hn d z) plain)
    (good : LiveCap.Timed z b.path.built.path) (hm : 0 < m) (room : 2^(n*d) ≤ 8*N) :
    ((logPath hm hn z b.path.built.path).map Slip.fee).sum ≤ pathLimit N := by
  let log := logPath hm hn z b.path.built.path
  have v : (log.map Slip.fee).sum ≤ log.length * blockLimit (8*N) := by
    refine List.sum_le_length_nsmul _ (blockLimit (8*N)) (fun k hk => ?_) |>.trans ?_
    · obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hk
      exact (log_bound hm b good room mem).1
    rw [List.length_map,smul_eq_mul]
  have dn : n*d ≤ 8*N := Nat.lt_two_pow_self.le.trans room
  have h : 0 < n := by omega
  have hd : 0 < d := (Nat.mul_pos (Nat.mul_pos h (Nat.two_pow_pos _))
    (Population.ell_pos n)).trans_le b.path.built.hd
  refine v.trans (Nat.mul_le_mul_right _ ((length_path hm hn z b.path).trans ?_))
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left d h).trans dn))
    (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right n hd).trans dn))

namespace Paid
variable (h : Paid n t L) (hl : 184921 ≤ L) (j : Aspect n t) (a : PageIndex n N) (i : choices n)

def pathLog : List Slip :=
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let b := route hl hd hu (h.job j.val j.property _ hd hu)
  let R := reserve hd hu (script h.large (depth a) j.val) h.large i
  logPath R.1 h.large (Adaptive.zero (binary j.val n n)) b.path.built.path

def pathBill := ((h.pathLog hl j a i).map Slip.fee).sum

theorem pathBill_bound : h.pathBill hl j a i ≤ pathLimit N := by
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let g := h.job j.val j.property _ hd hu
  let b := route hl hd hu g
  let R := reserve hd hu (script h.large (depth a) j.val) h.large i
  exact path_charge b (route_timed hl hd hu g) R.1 (page_budget h.large a)

theorem pathLog_ready (v : Slip) (hv : v ∈ h.pathLog hl j a i) : v.code.isSome := by
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let g := h.job j.val j.property _ hd hu
  let b := route hl hd hu g
  let R := reserve hd hu (script h.large (depth a) j.val) h.large i
  exact (log_bound R.1 b (route_timed hl hd hu g) (page_budget h.large a) hv).2

end Paid
end ThinMatmul.BudgetTransfer.Flat
