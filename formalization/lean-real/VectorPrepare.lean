import VectorStage
set_option cleanup.letToHave false

/-! Vector programs for a powered, flat table. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 235000
namespace ThinMatmul.BudgetTransfer
open IntegralAlgebra IntegralPlain ShortListScale SmoothOrders Layer
open GroupedCopies GroupedRect.Combine Transpose RawPort RawPort.Vector
open PowerDigits (wire block)
variable {I x y k m n q t d C u v M : ℕ}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

namespace Flat.Data
variable (a : Data I x y k m)
def vectorPrepared (h : a.Valid n d C) (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (left vec : E m → Prop)
    (hx : ∀ f ∈ a.X, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, left e.2)
    (hy : ∀ f ∈ a.Y, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2)
    (hz : ∀ f ∈ a.Z, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2)
    (bound : t ≤ M) (hi : I^t ≤ M) (xx : x^t ≤ M) (yy : y^t ≤ M) (hk : k^t ≤ M)
    (hr : a.r^t ≤ M) (hu : a.u ≤ M) (hv : a.v ≤ M) :
    (a.prepareCode h hn hc p s left vec hx hy hz).val.ReadyVectors (preFee M t) := by
  obtain ⟨rp,_,hu₀,hv₀⟩ := a.positive h s
  have xp := s.nonempty.trans_le (le_min_iff.mp s.fits).1
  have yp := s.nonempty.trans_le (le_min_iff.mp s.fits).2
  have tp := p.positive.2.1.ne'
  let R := Sparse.vector (GroupedRect.Combine.blocks I y k) blocks_nd a.rightSlots a.right_nd
    a.Y a.loadY (fun w => (a.ports w).2.1)
  let Z := Sparse.vector (GroupedRect.Combine.blocks I x k) blocks_nd a.outputSlots a.output_nd
    a.Z a.loadZ (fun w => (a.ports w).2.2)
  have gi : Guard M t I := ⟨s.copies,bound,hi,(Nat.le_self_pow tp _).trans hi⟩
  have gx : Guard M t x := ⟨xp,bound,xx,(Nat.le_self_pow tp _).trans xx⟩
  have gy : Guard M t y := ⟨yp,bound,yy,(Nat.le_self_pow tp _).trans yy⟩
  have gk : Guard M t k := ⟨s.nonempty,bound,hk,(Nat.le_self_pow tp _).trans hk⟩
  have gr : Guard M t a.r := ⟨rp,bound,hr,(Nat.le_self_pow tp _).trans hr⟩
  let right : Program R (seedFee M) :=
    seeded (m:=m) a.right a.ys a.target (fun w => w.2.1)
      ⟨fun w => (w.2.1,8),fun _ => rfl,fun _ => le_rfl⟩
      s.copies yp s.nonempty rp hu₀ gi.base gy.base gk.base gr.base hu
  let out : Program Z (seedFee M) :=
    seeded (m:=m) a.output a.zs a.target (fun w => w.2.2)
      ⟨fun w => (w.2.2,8),fun _ => rfl,fun _ => le_rfl⟩
      s.copies xp s.nonempty rp hv₀ gi.base gx.base gk.base gr.base hv
  let vr := RawPort.Vector.powered (wire a.r) (block I y k) a.rightCode R
    (Sparse.allowed vec a.rightSlots false _ hy) (Sparse.forward _ _ _ _ _ _ _) t
    p.positive.2.1 (right.widen (Nat.le_add_right _ 16)) (triple gi gy gk) (RawPort.Vector.single gr)
  let vd := RawPort.Vector.powered (block I x k) (wire a.r) a.outputCode Z.transpose
    (PathBatch.trans_allowed Z (Sparse.allowed vec a.outputSlots false _ hz))
    (Sparse.reverse_leg _ _ _ _ _ _ _) t
    p.positive.2.1 out.adjoint (RawPort.Vector.single gr) (triple gi gx gk)
  exact ⟨vr.code,vd.code,vr.inputs.generate,vd.outputs.generate⟩

end Flat.Data
end ThinMatmul.BudgetTransfer
