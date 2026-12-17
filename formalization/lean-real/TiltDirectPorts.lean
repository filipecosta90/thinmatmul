import TiltDirectPower

/-! Produce the exact operand tables of all three networks, with no
masks, interpolation table, or packet encoder in the direct branch. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5900

namespace ThinMatmul.BudgetTransfer.Flat.Data
open ShortListScale IntegralLayers IntegralAlgebra IntegralList
open GroupedCopies WindowPower StoppedList
open PowerDigits (wire block tensor)
variable {I x y k m n q t d C M : ℕ} (a : Data I x y k m)

open IntegralPlain SmoothOrders Layer
open GroupedRect.Combine Transpose RawPort RawPort.Vector
variable {u v P : ℕ}
set_option cleanup.letToHave false

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def wide_operands (hn : 513 ≤ n) (hm : M^2 ≤ n) (pos : 1 ≤ M)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k) (h : a.WideValid n d C M)
    (room : q ≤ u*v)
    (bound : t ≤ P) (hi : I^t ≤ P) (xx : x^t ≤ P) (yy : y^t ≤ P) (hk : k^t ≤ P)
    (hr : a.r^t ≤ P) (hu : a.u ≤ P) (hv : a.v ≤ P) (hs : a.s^t ≤ P) :
    OperandRun (((a.wideSourceCode hn hm pos p s h).2 u v room).1)
      (firstBill P t u v + 200) (preFee P t) := by
  let vec := fun z => Height (orders m) z (2^(bitCap n C))
  have hy : ∀ f ∈ a.Y, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2 := h.Y
  have hz : ∀ f ∈ a.Z, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2 := h.Z
 
  obtain ⟨rp,jp,hu₀,hv₀⟩ := a.wide_positive h s
  have xp := s.nonempty.trans_le (le_min_iff.mp s.fits).1
  have yp := s.nonempty.trans_le (le_min_iff.mp s.fits).2
  have tp := p.positive.2.1.ne'
  let R := Sparse.vector (GroupedRect.Combine.blocks I y k) blocks_nd a.rightSlots a.right_nd
    a.Y a.loadY (fun w => (a.ports w).2.1)
  let Z := Sparse.vector (GroupedRect.Combine.blocks I x k) blocks_nd a.outputSlots a.output_nd
    a.Z a.loadZ (fun w => (a.ports w).2.2)
  have gi : Guard P t I := ⟨s.copies,bound,hi,(Nat.le_self_pow tp _).trans hi⟩
  have gx : Guard P t x := ⟨xp,bound,xx,(Nat.le_self_pow tp _).trans xx⟩
  have gy : Guard P t y := ⟨yp,bound,yy,(Nat.le_self_pow tp _).trans yy⟩
  have gk : Guard P t k := ⟨s.nonempty,bound,hk,(Nat.le_self_pow tp _).trans hk⟩
  have gr : Guard P t a.r := ⟨rp,bound,hr,(Nat.le_self_pow tp _).trans hr⟩
  let right : Program R (seedFee P) :=
    seeded (m:=m) a.right a.ys a.target (fun w => w.2.1)
      ⟨fun w => (w.2.1,8),fun _ => rfl,fun _ => le_rfl⟩
      s.copies yp s.nonempty rp hu₀ gi.base gy.base gk.base gr.base hu
  let out : Program Z (seedFee P) :=
    seeded (m:=m) a.output a.zs a.target (fun w => w.2.2)
      ⟨fun w => (w.2.2,8),fun _ => rfl,fun _ => le_rfl⟩
      s.copies xp s.nonempty rp hv₀ gi.base gx.base gk.base gr.base hv
  let vr := RawPort.Vector.powered (wire a.r) (block I y k) a.rightCode R
    (Sparse.allowed vec a.rightSlots false _ hy) (Sparse.forward _ _ _ _ _ _ _) t
    p.positive.2.1 (right.widen (Nat.le_add_right _ 16)) (RawPort.Vector.triple gi gy gk) (RawPort.Vector.single gr)
  let vd := RawPort.Vector.powered (block I x k) (wire a.r) a.outputCode Z.transpose
    (PathBatch.trans_allowed Z (Sparse.allowed vec a.outputSlots false _ hz))
    (Sparse.reverse_leg _ _ _ _ _ _ _) t
    p.positive.2.1 out.adjoint (RawPort.Vector.single gr) (RawPort.Vector.triple gi gx gk)
  let l := a.first_program (ok := vec) h.X h.pad s p.positive.2.1 bound hi xx yy hs
    (jp.trans_le a.orig_le_slots) u v
  have hq : 0 < q := (phi_bounds hn).1.trans_le p.many
  have pu : 0 < u := Nat.pos_of_mul_pos_right (hq.trans_le room)
  have pv : 0 < v := Nat.pos_of_mul_pos_left (hq.trans_le room)
  let order := l.lists pu pv (pow_pos s.copies _) (pow_pos xp _) (pow_pos yp _)
  exact ⟨l.code.widen (Nat.le_add_right _ _),vr.code,vd.code,
    order.widen (Nat.le_add_left _ _),⟨vr.inputs.generate,vr.outputs.generate⟩,
    ⟨vd.inputs.generate,vd.outputs.generate⟩⟩

end ThinMatmul.BudgetTransfer.Flat.Data
