import AddressChartGrades
import LedgerRoots

/-! One full physical board per block on the retained path. The
register schedule already includes each spectator and spare index. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7600
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra SmoothOrders ShortListScale IntegerChoice
open IntegralAlgebra.Initial.Replay
open Cascade.Compile (Poly)
open PackedBranch (Job Dots Shapes Plan)
open LiveCap Inventory
open WindowPower SpareCopies
variable {n t L D N m s d : ℕ} {hn : 513 ≤ n} {z : Adaptive} {plain : Bool}
    {V : PackedBranch.Dots} {jobs : List PackedBranch.Job} {F G : PackedBranch.Shapes s} {q : PackedBranch.Plan s jobs F G}
    (hm : 0 < m) (b : Packed L (Adaptive.traces hn d z) plain)

/-- The ambient price is per complete block, independent of I.
Both input parameters to chartFee are upper bounds. -/
def chartMaximum (B : ℕ) := GradeMeter.chartFee B B

theorem chartMaximum_poly : Poly chartMaximum :=
  GradeMeter.chartFee_poly Poly.linear Poly.linear

def chartTotal (N : ℕ) :=
  let v := 8*N+(Ports.inputs b).slots.size
  ((logPath hm hn z b.path.built.path).map (fun _ => chartMaximum v)).sum

def chartLimit (L D N : ℕ) := 4*(8*N)*(2*(8*N)) *
  pageMaximum chartMaximum (8*N+viewBase (scaleCost L) D (8*N))

theorem chartLimit_poly (L D : ℕ) : Poly (chartLimit L D) := by
  have t := (Poly.constant 8).mul Poly.linear
  exact (((Poly.constant _).mul t).mul ((Poly.constant _).mul t)).mul
    (pageMaximum_poly chartMaximum_poly (t.add (basePrice_poly _ _)))

/-- A block in this exact log is covered for every valid order,
history indexing, multiplicity and placement into the paid array. -/
def Covered {X : Type} (z : Adaptive) (u : Site n d s jobs V) (q : PackedBranch.Plan s jobs F G)
    (B : ℕ) (all : Schedule X) [DecidableEq X] :=
  ∃ (mark : Marked (Adaptive.cfg n z) u.chunk q) (room : 2^(n*d) ≤ B),
    ∀ (o : LiveChart.Cut.Order u F) (A : Type) (r I c : ℕ)
      (rs : Schedule (Carrier (Initial.radius n+1) r (A × LiveChart.First I u.kept F)))
      (p : Carrier (Initial.radius n+1) r (A × LiveChart.First I u.kept F) ↪ X),
      rs.entries.Nodup → r ≤ 4*d → c ≤ 8*n^7 →
      all.total (fun i =>
        (GradeMeter.chartRow (LiveChart.Cost.fit u mark room) o mark rs p c i).fee) ≤ chartMaximum B

theorem chart_block (good : Timed z b.path.built.path) (room : 2^(n*d) ≤ 8*N)
    (v : Slip) (mem : v ∈ logPath hm hn z b.path.built.path) :
    ∃ (k : ℕ) (l : List PackedBranch.Job) (P R : PackedBranch.Shapes k) (U : PackedBranch.Dots) (q : PackedBranch.Plan k l P R)
      (x : PackedBranch.Pools) (ok : PackedBranch.Pooled l (n^50) U x) (u : Site n d k l U),
      v = ticket hm hn z q ok ∧
      Covered z u q (8*N+(Ports.inputs b).slots.size) (Ports.inputs b).slots := by
  rw [← Meter.path_eq] at mem
  obtain ⟨val,hit,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,_,_,_,g,seen,here⟩ := Meter.path_hit hm hn z _ hit
  obtain ⟨_,_,_,_,_,q,ok,_,_,whereat,rfl⟩ := Meter.group_hit hm hn z g here
  obtain ⟨u,_,_,mark⟩ := timed_site b good seen whereat
  have grow := room.trans (Nat.le_add_right (8*N) (Ports.inputs b).slots.size)
  refine ⟨_,_,_,_,_,q,_,ok,u,Meter.measured_eq ..,mark,grow,?_⟩
  intro o A r I c rs p nd len num
  exact GradeMeter.actual_table o mark _ grow rs nd p (Nat.le_add_left _ _) len num

theorem chart_path_charge (room : 2^(n*d) ≤ 8*N)
    (sz : (Ports.inputs b).slots.size ≤ viewBase (scaleCost L) D (8*N)) :
    chartTotal hm b N ≤ chartLimit L D N := by
  let v := 8*N+(Ports.inputs b).slots.size
  have per : chartMaximum v ≤ pageMaximum chartMaximum (8*N+viewBase (scaleCost L) D (8*N)) :=
    Finset.le_sup (f:=chartMaximum) (Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.add_le_add_left sz _)))
  let l := logPath hm hn z b.path.built.path
  have total : (l.map (fun _ => chartMaximum v)).sum ≤ l.length * chartMaximum v := by
    rw [List.map_const',List.sum_replicate,smul_eq_mul]
  have dn : n*d ≤ 8*N := Nat.lt_two_pow_self.le.trans room
  have h : 0 < n := by omega
  have hd : 0 < d := (Nat.mul_pos (Nat.mul_pos h (Nat.two_pow_pos _))
    (Population.ell_pos n)).trans_le b.path.built.hd
  refine total.trans (Nat.mul_le_mul ((length_path hm hn z b.path).trans ?_) per)
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left d h).trans dn))
    (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right n hd).trans dn))

namespace Paid
open private page_small viewOf from WindowReceipt
variable (h : Paid n t L) (hl : 184921 ≤ L)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
    (j : Aspect n t) (a : PageIndex n N) (i : choices n)

def chartBill :=
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let job := h.job j.val j.property _ hd hu
  let b := route hl hd hu job
  let R := code (hn:=h.large) (j:=j.val) hd hu i
  chartTotal R.1 b N

include deg in
theorem chartBill_le : h.chartBill hl j a i ≤ chartLimit L D N := by
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let job := h.job j.val j.property _ hd hu
  let b := route hl hd hu job
  let R := code (hn:=h.large) (j:=j.val) hd hu i
  have slots : (Ports.inputs b).slots.size ≤ viewBase (scaleCost L) D (8*N) :=
    (page_small h hl deg j a i (h.kits hl j a i)).s
  exact chart_path_charge R.1 b (page_budget h.large a) slots
end Paid
end ThinMatmul.BudgetTransfer.Flat
