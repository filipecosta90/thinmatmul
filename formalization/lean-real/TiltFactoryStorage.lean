import TiltFactoryView
import WindowFullReceipt

/-! Encode all three direct maps, including the address tables. The
record parser recovers each payload before any continuation. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6100
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra ShortListScale SmoothOrders Writing
open Aspect.Scale (eraseSteps)
open GroupedRect.Combine
variable {I x y k m n d N D L C t M B q : ℕ}

theorem View.wide_ready (w : View I x y k m) (small : w.Small B)
    (h : w.extract.WideValid n d C M) (blank : w.bands = [])
    (base : Fits I x y k) (cap : bitCap n C ≤ B) (pad : w.extract.D ≤ B) :
    Ready w.extract B := by
  have inp : I*(y*k) ≤ B := by
    simpa only [blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size] using small.ys
  have out : I*(x*k) ≤ B := by
    simpa only [blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size] using small.zs
  have cp := base.copies
  have kp := base.nonempty
  have yp := kp.trans_le (le_min_iff.mp base.fits).2
  have empty : w.extract.tests = [] := by simp only [extract,blank,List.map_nil]
  refine ⟨small.j,small.s,small.u,small.v,small.r,small.P,small.Q,small.B,
    pad.trans (by omega),h.scale.trans cap,?_,?_,?_,
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos yp kp)).trans inp,
    (Nat.le_mul_of_pos_right _ kp).trans ((Nat.le_mul_of_pos_left _ cp).trans out),
    (Nat.le_mul_of_pos_right _ kp).trans ((Nat.le_mul_of_pos_left _ cp).trans inp),
    small.ys,small.zs,?_,?_,small.dim,?_⟩
  · simpa only [extract,store,eraseSteps,List.length_map] using small.X
  · simpa only [extract,store,eraseSteps,List.length_map] using small.Y
  · simpa only [extract,store,eraseSteps,List.length_map] using small.Z
  · simp [empty]
  · simp [empty]
  · have co := Nat.pow_le_pow_right (by decide : 0 < 2) (cap.trans (Nat.le_add_left B (B*B)))
    intro z hz
    simp only [Data.payload,List.mem_append] at hz
    rcases hz with ((hz|hz)|hz)|hz
    · exact (Payload.edge (m:=m) w.f (eraseSteps w.X) h.X z hz).trans co
    · exact (Payload.edge (m:=m) w.g (eraseSteps w.Y) h.Y z hz).trans co
    · exact (Payload.edge (m:=m) w.h (eraseSteps w.Z) h.Z z hz).trans co
    · simp [empty,Payload.grades] at hz

theorem View.wide_bounds (w : View I x y k m) (hn : 513 ≤ n)
    (hm : M^2 ≤ n) (hc : 40080 ≤ C)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (size : m ≤ 2^commonBits n) (h : w.extract.WideValid n d C M) (blank : w.bands = [])
    (fit : 2^(n*q) ≤ N) (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D)
    (posY : 0 < w.Y.length) (posZ : 0 < w.Z.length) :
    w.Small (viewBase C D N) ∧ Ready w.extract (viewBase C D N) := by
  have small := w.wide_small hn hm hc p s size h blank fit sizes posY posZ
  have cap : 2^q ≤ N := (guarded_power p fit).1
  have top : N^C ≤ viewBase C D N := by unfold viewBase; omega
  refine ⟨small,w.wide_ready small h blank s ?_ ?_⟩
  · rw [bitCap,mul_comm,pow_mul]
    exact (Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide : 0 < 2) p.many).trans cap) _).trans top
  · exact (Nat.le_self_pow p.positive.2.1.ne' _).trans
      ((Tilt.pad_power h.growth hm hn hc p cap).trans top)

def View.price_direct (w : View I x y k m)
    (small : w.Small (viewBase C D N)) (ok : Ready w.extract (viewBase C D N)) :
    {r : Data I x y k m × ℕ // r.1 = w.extract ∧ r.2 ≤ fullLimit C D N ∧
      r.1.Writable (viewBase C D N)} := by
  let z := w.priced small
  let bytes := z.out.1.bytes (viewBase C D N)
  have ready : Ready z.out.1 (viewBase C D N) := z.ok.symm ▸ ok
  exact ⟨(z.out.1,z.out.2 + bytes.length),z.ok,
    Nat.add_le_add (z.paid.trans (Nat.le_add_right _ _)) (written ready),writable ready⟩

end ThinMatmul.BudgetTransfer.Flat
