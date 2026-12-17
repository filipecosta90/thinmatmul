import MeshJointDeck
import MeshJointBilling

/-! Bézout table cost for the actual simultaneous program. The explicit
table pass uses sums of the advertised layer exponents. At every order,
clearing the three arrays gives precisely that power of the modulus. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh
open Scale SmoothOrders ShortListScale BudgetTransfer.Flat IntegralPlain
variable {s : Size} {C A n d : ℕ}
namespace JointTable

theorem layers_bound {m I x y k r P b v p : ℕ} {hm : 0<m}
    (l : Scale.Layers hm I x y k r P b v p) (hr : 0<r) :
    l.ax.length+l.ay.length+l.az.length ≤ 3*v := by
  have small {S : Type} (s : Schedule S) (x : S) (len : ℕ) :
      len ≤ Layer.Sparse.vectorCost s P len := by
    have pos : 0<s.size := List.length_pos_of_mem (s.covers x)
    exact (Nat.le_mul_of_pos_left len (show 0<3*(P+1) by positivity)).trans
      (Nat.le_mul_of_pos_left _ pos)
  let q := l.ports ⟨0,hr⟩
  have h := small l.sx q.1 l.ax.length
  have i := small l.sy q.2.1 l.ay.length
  have j := small l.sz q.2.2 l.az.length
  have hx := l.wx
  have hy := l.wy
  have hz := l.wz
  omega

theorem resource_pos (C n d : ℕ) : 0<resources C n d := by
  unfold resources seed capacity reservation
  positivity

theorem expense_fits (C n d : ℕ) : expense d ≤ fuel C n d :=
  (Nat.le_self_pow (by decide : 20 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (resource_pos C n d))

theorem deck_limit (u : Itinerary s C A n d) (hn : 513≤n) (hd : Φ n≤d) (deck : Engine.Deck u hn) :
    fees (cells u hn deck) (combineBits n (bits n d)) ≤ envelope (fuel C n d) := by
  rw [cells_eq]
  have small := Engine.orders hn u.brief
  obtain ⟨_,card,_,_,_,common⟩ := Scale.room_cost hn hd
  have e := expense_fits C n d
  refine limit _ _ _ (fun i => ⟨(small.1 i).1,small.2.1 i⟩)
    (degree_cap u hn deck) ?_ (card.trans e) (common.trans e) e
  intro i
  exact (layers_bound (deck i) (resource_pos C n d)).trans
    (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left (resources C n d)
      (Nat.pow_le_pow_right (show 0<expense d by unfold expense; positivity) (by decide : 5≤20))))

end JointTable

open JointTable
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

def jointFee (u : Itinerary s C A n d) (hn : 513≤n) (hd : Φ n≤d) :=
  fees (cells u hn (Engine.scripts u hn hd)) (combineBits n (bits n d))

theorem jointFee_poly : ∃ k : ℕ, ∀ {z : Size} {C A n d : ℕ} (u : Itinerary z C A n d)
    (hn : 513≤n) (hd : Φ n≤d), jointFee u hn hd ≤ (fuel C n d+2)^k := by
  obtain ⟨k,h⟩ := envelope_poly
  exact ⟨k, fun u hn hd => (deck_limit u hn hd _).trans (h _)⟩

theorem joint_widths (u : Itinerary s C A n d) (hn : 513≤n) (hd : Φ n≤d) :
    Widths (modulus u) (degree u hn (Engine.scripts u hn hd)) (bits n d) := by
  have ok := Engine.orders hn u.brief
  exact JointTable.control _ _ (JointTable.sizes _ _ (fun i => ⟨(ok.1 i).1,ok.2.1 i⟩) (degree_cap u hn _))

end ThinMatmul.Aspect.Mesh
