import MeshEmitLayers
import MeshEmitRate

/-! For each itinerary the same metered table interpreter emits precisely
the simultaneous signed program supplied to the shape search. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5900
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh
open Scale SmoothOrders ShortListScale IntegralPlain BudgetTransfer
open GroupedRect.Combine (Batch)
open WordRAM.Flat.Registers
variable {s : Size} {C A n d : ℕ}

namespace Emit
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

def bill (u : Itinerary s C A n d) (hn : 513≤n) (hd : Φ n≤d) :
    {a : Straight.Sim u.num (u.width .y) (u.width .z) (u.width .x) × ℕ //
      a.1 = Engine.circuit u hn hd ∧ a.2 ≤ meter (fuel C n d)} := by
  let m := Engine.moduli n (Loan.trace u.ts)
  let b := rawLimit (fuel C n d)
  let v := Engine.scripts u hn hd
  let S := fun i => (v i).supplied.1
  let N := fun i => (v i).supplied.2.val
  obtain ⟨s₁,s₂,s₃⟩ := Engine.sizes u hn hd
  have hi := u.num_pos
  have hx := u.width_pos .y
  have hy := u.width_pos .z
  have hk := u.width_pos .x
  have hr : resources C n d ≤ b := (resources_le ..).trans (raw_big _).2
  have ci := (Nat.le_mul_of_pos_right _ (Nat.mul_pos hx hy)).trans (s₁.trans hr)
  have u₁ := (Nat.le_mul_of_pos_left _ hi).trans (s₁.trans hr)
  have cx := (Nat.le_mul_of_pos_right _ hy).trans u₁
  have cy := (Nat.le_mul_of_pos_left _ hx).trans u₁
  have ck := (Nat.le_mul_of_pos_left _ hy).trans
    ((Nat.le_mul_of_pos_left _ hi).trans (s₂.trans hr))
  have large : 2≤b := (show 2 ≤ 2304 by decide).trans (raw_big _).1
  let ns := fun i => names (v i) (WireNames.Labels.ordinal hr) (WireNames.Labels.ordinal hr)
    (WireNames.Labels.ordinal hr) large ci cx cy (Nat.mul_pos hi (Nat.mul_pos hx hy))
  have streams (i) : streamSize (N i) ≤ b :=
    (stream (v i)).trans ((Nat.mul_le_mul_left _ (depth_le C n d)).trans (Nat.le_add_left ..))
  have hm := Engine.orders hn u.brief
  have rank (i) : Fourier.rank (SmoothOrders.orders (m i)) ≤ b :=
    (IntegralAlgebra.rank_bound (hm.1 i).1).trans ((hm.2.1 i).trans
      (((Scale.room_cost hn hd).2.2.1.trans (JointTable.expense_fits C n d)).trans (raw_big _).2))
  let w := routed m S N ns (raw_big _).1 streams ci cx ck rank (fun _ => hr)
  exact ⟨issue m S N w, issue_exact m S N w,
    bound hn hd u.brief S N w (fun i => (v i).supplied.2.property) hi hx hy hk s₁ s₂ s₃⟩

end Emit

def emitFee (u : Itinerary s C A n d) (hn : 513≤n) (hd : Φ n≤d) :=
  (Emit.bill u hn hd).val.2 * (Emit.word (fuel C n d))^2

theorem emitFee_poly : ∃ k : ℕ, ∀ {z : Size} {C A n d : ℕ} (u : Itinerary z C A n d)
    (hn : 513≤n) (hd : Φ n≤d), emitFee u hn hd ≤ (fuel C n d+2)^k := by
  obtain ⟨k,h⟩ := Emit.polynomial.mul (Emit.word_poly.power 2)
  exact ⟨k,fun u hn hd => (Nat.mul_le_mul_right _ (Emit.bill u hn hd).property.2).trans (h _)⟩

end ThinMatmul.Aspect.Mesh
