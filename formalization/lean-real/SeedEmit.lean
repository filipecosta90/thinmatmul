import SeedBuilt
import SeedValidate

/-! The complete page exporter consumes the sparse rows and emits an
integer payload at the metadata dimensions and chosen modulus. -/
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 2200000
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra SmoothOrders SingleRun ShortListScale IntegerChoice
open RunLoans
variable {n d L t N : ℕ} {hn : 513 ≤ n} {j : Fin (n+1)}
  (hl : 184921 ≤ L) (hd : Φ n ≤ d) (hu : d ≤ n^5)
  (g : Marks hn d L j) (i : choices n)

theorem render_seed (u : Kits hl hd hu g i) :
    (render hl hd hu g i u).Represented n d (scaleCost L) := by
  have hn' : 0 < n := by omega
  let a := script hn d j
  let z := Adaptive.zero (binary j n n)
  let v := u.1.view u.2 (2^(tiltBits n d 0+2*Φ n)) (room hl hd hu g i)
  change (View.exportAt _ _ _ (side_eq L a 1) (side_eq L a 2) (side_eq L a 0) v).Represented _ _ _
  rw [View.export_eq]
  have bound := (tilt_area (z:=z) hn hd hu (le_trans (by decide : 10504 ≤ 184921) hl) g.paid g.fin).2.2
  have cap : Packed.space L n d ≤ actualCopies L a * (final L a 1 * final L a 2) *
      2^(tiltBits n d (z.M n)+2*Φ n) := by
    rw [← Nat.mul_assoc,Nat.mul_comm _ (2^_)]
    apply RunLoans.tilt_padded hn hu _ bound
    unfold reservation
    rw [Nat.mul_add,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add_left (Nat.mul_div_le _ _) _
  have hc : 2*(7*L+10267+2) ≤ scaleCost L := Nat.le_add_right _ _
  have size : widePad n d 0 ≤ Real.exp ((scaleCost L:ℝ)*Φ n) := by
    have e := pad_le (d:=d) (M:=0) hn' (scale_le L)
    simpa only [padLimit,ite_true] using e
  exact u.1.represented u.2 (by omega) (room hl hd hu g i)
    hc (le_min_iff.mp g.fit).1 cap (Nat.two_pow_pos _) size

theorem render_valid (u : Kits hl hd hu g i) :
    (render hl hd hu g i u).Valid n d (scaleCost L) :=
  (render_seed hl hd hu g i u).valid

def emit (u : Kits hl hd hu g i) :
    {w : (metadata hn d L j).Program i // w.Valid n d (scaleCost L)} := by
  rw [description]
  dsimp only
  unfold Header.Program Header.modulus
  dsimp only
  rw [get_record]
  exact ⟨render hl hd hu g i u,render_valid hl hd hu g i u⟩

def Paid.build (h : Paid n t L) (hl : 184921 ≤ L) (N : ℕ)
    (build : ∀ (j : Aspect n t) (a : PageIndex n N) (i : choices n),
      let hd : Φ n ≤ depth a := (depthIndex a).property
      let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
      Kits hl hd hu (h.job j.val j.property _ hd hu) i) :
    Input n t L N where
  ready := h.ready hl
  large := hl
  get j a i := emit hl (depthIndex a).property (Nat.le_of_lt_succ (depthIndex a).val.isLt)
    (h.job j.val j.property _ (depthIndex a).property (Nat.le_of_lt_succ (depthIndex a).val.isLt)) i (build j a i)

end ThinMatmul.BudgetTransfer.Flat
