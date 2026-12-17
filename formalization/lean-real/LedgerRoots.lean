import GradeMeterRoots
import FullGenerator
import ResiduePaid
import WindowBitReceipt

/-! Charge the physical root grades on the same layout and modulus
as the generated catalog. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6800
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra SmoothOrders ShortListScale IntegerChoice
open IntegralAlgebra.Initial.Replay
open Cascade.Compile (Poly)
open private page_small viewOf from WindowReceipt
variable {n t L D N : ℕ}

theorem at_size {f g : ℕ → ℕ} (h : Poly f) (e : Poly g) : Poly (fun i => f (g i)) := by
  obtain ⟨k,b⟩ := h
  obtain ⟨d,s⟩ := (e.add (Poly.constant 2)).power k
  exact ⟨d,fun i => (b _).trans (s i)⟩

theorem basePrice_poly (C D : ℕ) : Poly (fun i => viewBase C D (8*i)) := by
  have u : Poly (viewBase C D) :=
    ((((Poly.constant 2).add ((Poly.constant C).mul Poly.linear)).add
      (Poly.linear.power C)).add (Poly.linear.power 2456)).add (regBound_poly C D)
  exact at_size u ((Poly.constant _).mul Poly.linear)

def initialLimit (L D N : ℕ) := viewBase (scaleCost L) D (8*N) *
  pageMaximum GradeMeter.rootFee (8*N)

theorem initialLimit_poly (L D : ℕ) : Poly (initialLimit L D) :=
  (basePrice_poly _ _).mul
    (pageMaximum_poly (GradeMeter.root_poly Poly.linear) ((Poly.constant 8).mul Poly.linear))

namespace Paid
variable (h : Paid n t L) (hl : 184921 ≤ L)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
    (j : Aspect n t) (a : PageIndex n N) (i : choices n)

def rootCharge :=
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let job := h.job j.val j.property _ hd hu
  let b := plan hl hd hu job
  let R := code (hn:=h.large) (j:=j.val) hd hu i
  (Ports.inputs b).slots.total (fun z => (GradeMeter.initial R z.2.val (depth a)).fee)

include deg in
theorem rootCharge_le : h.rootCharge hl j a i ≤ initialLimit L D N := by
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let job := h.job j.val j.property _ hd hu
  let b := plan hl hd hu job
  let R := code (hn:=h.large) (j:=j.val) hd hu i
  have paid := GradeMeter.table R L h.large (by rw [Nat.mul_assoc];exact hd) hu
    (Ports.inputs b).slots
  have slots : (Ports.inputs b).slots.size ≤ viewBase (scaleCost L) D (8*N) :=
    (page_small h hl deg j a i (h.kits hl j a i)).s
  have nN := (Sweep.room h.large hd (page_budget h.large a)).1
  exact paid.trans (Nat.mul_le_mul slots
    (Finset.le_sup (f:=GradeMeter.rootFee) (Finset.mem_range.mpr (Nat.lt_succ_of_le nN))))

end Paid
end ThinMatmul.BudgetTransfer.Flat

