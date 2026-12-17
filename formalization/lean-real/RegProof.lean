import RegStage

/-! Length of the exact algebra programs fed into coordinate
projection by the finite-book compiler. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 235000
namespace ThinMatmul.BudgetTransfer
open IntegralAlgebra IntegralPlain ShortListScale SmoothOrders Layer
open GroupedCopies GroupedRect.Combine Transpose WireNames
open PowerDigits (wire block)
variable {I x y k m n q t d C u v M : ℕ}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

structure StoppedCode.PortLabels {K : Type} [Lean.Grind.CommRing K]
    (s : StoppedCode K n q d t I x y k C) (M : ℕ) where
  slot : Labels M 1 s.S
  inpos : Nonempty s.J
  right : Labels M (7*t+3) s.right.Reg
  out : Labels M (7*t+3) s.decode.Reg

def NamedSource {B : Budget} (a : Emitted B I x y k m q) (room : q ≤ u*v) (M t : ℕ) :=
  NamedRaw M t ((a.2 u v room).1)

def ord3 {r : ℕ} (up : 2 ≤ M) (h : r ≤ M) : Labels M 3 (Dense.Reg (Fin r) (Fin r)) :=
  let f := Labels.ordinal h
  f.plus (f.plus (.zero M) up) up

def triple {I x y : ℕ} (hi : I ≤ M) (hx : x ≤ M) (hy : y ≤ M) :
    Labels M 5 (GroupedRect.Combine.Block I x y) :=
  (Labels.ordinal hi).pair ((Labels.ordinal hx).pair (.ordinal hy))

private theorem smaller {x i : ℕ} (h : x^t ≤ M) (hp : 0 < x) (e : i ≤ t) :
    x^i ≤ M := (Nat.pow_le_pow_right hp e).trans h

namespace Flat.Data
variable (a : Data I x y k m)
def preparedNames (h : a.Valid n d C) (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (left vec : E m → Prop)
    (hx : ∀ f ∈ a.X, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, left e.2)
    (hy : ∀ f ∈ a.Y, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2)
    (hz : ∀ f ∈ a.Z, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2)
    (up : 2 ≤ M) (hi : I^t ≤ M) (xx : x^t ≤ M) (yy : y^t ≤ M) (hk : k^t ≤ M)
    (hr : a.r^t ≤ M) (hs : a.s ≤ M) (hu : a.u ≤ M) (hv : a.v ≤ M) :
    (a.prepareCode h hn hc p s left vec hx hy hz).val.PortLabels M := by
  obtain ⟨rp,jp,_⟩ := a.positive h s
  have xp := s.nonempty.trans_le (le_min_iff.mp s.fits).1
  have yp := s.nonempty.trans_le (le_min_iff.mp s.fits).2
  have tp := p.positive.2.1.ne'
  let R := Sparse.vector (GroupedRect.Combine.blocks I y k) blocks_nd a.rightSlots a.right_nd
    a.Y a.loadY (fun w => (a.ports w).2.1)
  let Z := Sparse.vector (GroupedRect.Combine.blocks I x k) blocks_nd a.outputSlots a.output_nd
    a.Z a.loadZ (fun w => (a.ports w).2.2)
  have vr := WireNames.powered (wire a.r) (block I y k) a.rightCode R
    (Sparse.allowed vec a.rightSlots false _ hy) (Sparse.forward _ _ _ _ _ _ _) t
    up (ord3 up hu) (triple ((Nat.le_self_pow tp _).trans hi) ((Nat.le_self_pow tp _).trans yy)
      ((Nat.le_self_pow tp _).trans hk)) (fun i ie => (Labels.ordinal (smaller hr rp ie)).extend (by decide))
  have vd := WireNames.powered (block I x k) (wire a.r) a.outputCode Z.transpose
    (PathBatch.trans_allowed Z (Sparse.allowed vec a.outputSlots false _ hz))
    (Sparse.reverse_leg _ _ _ _ _ _ _) t
    up (ord3 up hv) ((Labels.ordinal ((Nat.le_self_pow tp _).trans hr)).extend (by decide))
    (fun i ie => triple (smaller hi s.copies ie) (smaller xx xp ie) (smaller hk s.nonempty ie))
  exact ⟨Labels.ordinal hs,⟨⟨0,jp⟩⟩,vr,vd⟩


end Flat.Data
end ThinMatmul.BudgetTransfer
