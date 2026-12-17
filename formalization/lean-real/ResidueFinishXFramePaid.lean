import ResidueFinishXPaid
import ResidueFinishXFrameFee

/-! Charge the full passive frame and identify every source index with
the physical address in the executable start program. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open Initial
open SmoothOrders (needed lengthAt Reserved)
open Population (ell r ell_pos)
variable {n M H p d V U : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
    (R : Reserved n H (lengthAt n gs) p M W)

def frames (hm : 0 < M) {w : ℕ} (hw : 0 < w) (dv : w ∣ M) (n d : ℕ) :=
  (pieces n d).map (fun a => outer hm hw dv n d a.length)

def frameBill (hm : 0 < M) {w : ℕ} (hw : 0 < w) (dv : w ∣ M) (n d : ℕ) :=
  ((pieces n d).map (fun a => frameCharge hm hw dv n d a.length)).sum

theorem frames_eq (d : ℕ) :
    frames R.1 (pos_order R) (fit_order R).2.2 n d =
      (pieces n d).map (fun a : List (Fin (2*d)) =>
        let _inst : DecidableEq (SpareCopies.cells (radius n+1) (rows R a.length)) :=
          (Replay.Decisions.copies (roots R) a.length).cellsEq _
        oracle (Replay.duplicate (idle n d a.length)
          (Replay.duplicate (suffixSize R d a.length) (Replay.one R a.length))).fs
          (frameRows R d a.length).entries) :=
  List.map_congr_left fun a _ => outer_eq R d a.length

theorem frameBill_le (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d)
    (nn : n ≤ U) (dd : d ≤ U) (small : M ≤ U^2456) (capacity : countSlots n d ≤ V) :
    frameBill R.1 (pos_order R) (fit_order R).2.2 n d ≤ 10*U*envelope (inputCap U V) := by
  have hp : 0 < n := by omega
  have pd := (Nat.mul_pos (Nat.mul_pos hp (Nat.two_pow_pos _)) (ell_pos n)).trans_le hd
  have rad : radius n ≤ V := by
    have va : 0 < reserve n d := Nat.mul_pos pd (Nat.mul_pos (Nat.two_pow_pos _) (ell_pos n))
    have vb := (pos_order R).trans_le (fit_order R).2.1
    apply le_trans _ capacity
    unfold countSlots
    apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos vb))
    simpa only [pow_one] using (Nat.pow_le_pow_right (Nat.succ_pos (radius n)) va |>.trans' (show radius n ≤ (radius n+1)^1 by simp))
  have num : (pieces n d).length ≤ 10*U :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (ell_pos _))).trans
      ((count hn hd).trans (Nat.mul_le_mul_left _ nn))
  unfold frameBill
  refine (List.sum_le_length_nsmul _ (envelope (inputCap U V)) (fun c hc => ?_)).trans ?_
  · obtain ⟨a,mem,rfl⟩ := List.mem_map.mp hc
    have ht : a.length ≤ 2*d :=
      RootSlices.short (Initial.disjoint hn hd mem)
    have fit := short hn hd a mem
    have sz := (frame_size R fit ht).trans capacity
    have d1 := Nat.mul_le_mul ht (size_roots R)
    have d2 : a.length*(roots R).length ≤ 2*U*(U+1) := d1.trans (by gcongr)
    have d3 : a.length ≤ 2*U*(U+1) := ht.trans
      ((Nat.mul_le_mul_left _ dd).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    have pw : Initial.width n ≤ Initial.width U := by unfold Initial.width;gcongr
    have w := (Nat.le_of_dvd R.1 (fit_order R).2.2).trans small
    have pos := R.1
    apply (frameCharge_bound R d a.length).trans
    apply budget_le <;> unfold inputCap <;> omega
  · rw [List.length_map,smul_eq_mul]
    exact Nat.mul_le_mul_right _ num

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric

namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra SmoothOrders ShortListScale IntegerChoice
open IntegralAlgebra.Modular.Expr.Select
open Cascade.Compile (Poly)
open private page_small viewOf from WindowReceipt
variable {n t L D N : ℕ}

namespace Paid
variable (h : Paid n t L) (hl : 184921 ≤ L)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
    (j : Aspect n t) (a : PageIndex n N) (i : choices n)

def xFrameBill :=
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let job := h.job j.val j.property _ hd hu
  let b := plan hl hd hu job
  let R := code (hn:=h.large) (j:=j.val) hd hu i
  (Ports.inputs b).slots.size *
    Numeric.frameBill R.1 (Initial.pos_order R) (Initial.fit_order R).2.2 n (depth a)

include deg in
theorem xFrameBill_le : h.xFrameBill hl j a i ≤ xLimit L D N := by
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let job := h.job j.val j.property _ hd hu
  let b := plan hl hd hu job
  let R := code (hn:=h.large) (j:=j.val) hd hu i
  have v : (Ports.inputs b).slots.size ≤ viewBase (scaleCost L) D (8*N) :=
    (page_small h hl deg j a i (h.kits hl j a i)).s
  have small : Initial.countSlots n (depth a) ≤ viewBase (scaleCost L) D (8*N) := by
    have p : 0 < SingleRun.Spare.start L n (depth a) :=
      Nat.add_pos_left (Nat.two_pow_pos _) _
    apply le_trans _ v
    erw [Ports.inputs_eq,Packed.layout_slots,Packed.space_eq]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos p (Nat.two_pow_pos _))
  obtain ⟨nn,mm⟩ := Sweep.room h.large hd (page_budget h.large a)
  have sz := (order_code (script h.large (depth a) j.val) h.large (by simp)
    b.path.built.hd hu).2.1 i
  have dn : depth a ≤ 8*N := (Nat.le_mul_of_pos_left _ (show 0 < n by have := h.large;omega)).trans
    (Nat.lt_two_pow_self.le.trans (page_budget h.large a))
  exact Nat.mul_le_mul v (Numeric.frameBill_le R h.large b.path.built.hd
    nn dn (sz.trans mm) small)
end Paid
end ThinMatmul.BudgetTransfer.Flat
