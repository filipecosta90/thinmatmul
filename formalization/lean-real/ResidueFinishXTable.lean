import ResidueFinishXUniform

/-! Produce and price every local table used in the root initialization.
The schedule is the actual break-up of the 2d roots. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7200
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open BudgetTransfer.Flat Cascade.Compile
open SmoothOrders (needed lengthAt Reserved)
open Initial
open Population (ell r ell_pos)
variable {n M H p d V U : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
    (R : Reserved n H (lengthAt n gs) p M W)

def tables (hm : 0 < M) {w : ℕ} (hw : 0 < w) (dv : w ∣ M) (n d : ℕ) :=
  (pieces n d).map (fun a : List (Fin (2*d)) => materialize hm hw dv (radius n) a.length)

def tableBill (hm : 0 < M) {w : ℕ} (hw : 0 < w) (dv : w ∣ M) (n d : ℕ) :=
  ((pieces n d).map (fun a : List (Fin (2*d)) => charge hm hw dv (radius n) a.length)).sum

theorem tables_eq (d : ℕ) :
    tables R.1 (pos_order R) (fit_order R).2.2 n d =
      (pieces n d).map (fun a : List (Fin (2*d)) =>
        let _inst : DecidableEq (SpareCopies.cells (radius n+1) (rows R a.length)) :=
          (Replay.Decisions.copies (roots R) a.length).cellsEq _
        oracle (Replay.one R a.length).fs
          (Layer.Layout.cellSchedule (radius n) (rows R a.length)).entries) :=
  List.map_congr_left fun a _ => materialize_eq R a.length

def inputCap (U V : ℕ) := U^2456 + V + 2*U*(U+1) + Initial.width U

theorem inputCap_poly {f g : ℕ → ℕ} (u : Poly f) (v : Poly g) :
    Poly (fun i => inputCap (f i) (g i)) :=
  (((u.power 2456).add v).add (((Poly.constant 2).mul u).mul (u.add (Poly.constant 1)))).add
    ((u.power 4).mul ((u.power 26).add (Poly.constant 2)))

theorem tableBill_le (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d)
    (nn : n ≤ U) (dd : d ≤ U) (small : M ≤ U^2456) (capacity : countSlots n d ≤ V) :
    tableBill R.1 (pos_order R) (fit_order R).2.2 n d ≤ 10*U*envelope (inputCap U V) := by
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
  unfold tableBill
  refine (List.sum_le_length_nsmul _ (envelope (inputCap U V)) (fun c hc => ?_)).trans ?_
  · obtain ⟨a,mem,rfl⟩ := List.mem_map.mp hc
    have ht : a.length ≤ 2*d :=
      RootSlices.short (Initial.disjoint hn hd mem)
    have fit := short hn hd a mem
    have sz := (slots R fit ht).trans capacity
    have d1 := Nat.mul_le_mul ht (size_roots R)
    have d2 : a.length*(roots R).length ≤ 2*U*(U+1) := d1.trans (by gcongr)
    have d3 : a.length ≤ 2*U*(U+1) := ht.trans
      ((Nat.mul_le_mul_left _ dd).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    have pw : Initial.width n ≤ Initial.width U := by unfold Initial.width;gcongr
    have w := (Nat.le_of_dvd R.1 (fit_order R).2.2).trans small
    apply (charge_bound R a.length).trans
    apply budget_le <;> unfold inputCap <;> omega
  · rw [List.length_map,smul_eq_mul]
    exact Nat.mul_le_mul_right _ num

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
