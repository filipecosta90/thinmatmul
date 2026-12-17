import TiltDirectLabel
import RegProof

/-! Actual register trees for the direct source. All three maps use
the original finite table dimensions and the same tensor order. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5900

namespace ThinMatmul.BudgetTransfer.Flat.Data
open ShortListScale IntegralLayers IntegralAlgebra IntegralList
open GroupedCopies WindowPower StoppedList
open PowerDigits (wire block tensor)
variable {I x y k m n q t d C M : ℕ} (a : Data I x y k m)

open GroupedRect GroupedRect.Combine
open Transpose ScanCircuit FiniteFormula
open IntegralPlain SmoothOrders Layer WireNames
open private smaller from RegProof
variable {ok : E m → Prop} {u v P : ℕ}
set_option cleanup.letToHave false

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

variable (allowed : ∀ f ∈ a.X, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
  (pad : a.layout.slots.size ≤ a.layout.orig.size*a.D)

def powered_labels (ht : 0 < t) (sp : 0 < a.s) (up : 2 ≤ P)
    (hi : I^t ≤ P) (xx : x^t ≤ P) (yy : y^t ≤ P) (hs : a.s^t ≤ P) :
    Labels P (7*t) (a.power_left allowed pad t ht).1.Reg := by
  let inp := triple ((Nat.le_self_pow ht.ne' _).trans hi) ((Nat.le_self_pow ht.ne' _).trans xx)
    ((Nat.le_self_pow ht.ne' _).trans yy)
  have raw : Labels P 7 (a.single_left allowed pad).1.Reg :=
    (inp.plus (.zero P) up).plus (ord3 up ((Nat.le_self_pow ht.ne' _).trans hs)) up
  unfold power_left
  generalize a.single_left allowed pad = root at raw ⊢
  obtain ⟨L,cost,hl,ev⟩ := root
  dsimp only at raw ⊢
  exact WireNames.branch_powered (wire a.s) (block I x y) a.leftMatrix L hl ev t up raw inp
    (fun i le => (Labels.ordinal (smaller hs sp le)).extend (by decide))

def first_labels (ht : 0 < t) (sp : 0 < a.s) (up : 2 ≤ P)
    (hi : I^t ≤ P) (xx : x^t ≤ P) (yy : y^t ≤ P) (hs : a.s^t ≤ P)
    (copies : 7 ≤ I) (xp : 0 < x) (yp : 0 < y) (uu : u ≤ P) (vv : v ≤ P) :
    bounded P (a.first_raw allowed pad t ht u v).1 := by
  have labels := a.powered_labels allowed pad ht sp up hi xx yy hs
  unfold first_raw
  generalize a.power_left allowed pad t ht = root at labels ⊢
  obtain ⟨L,cost,hl,ev⟩ := root
  dsimp only at labels ⊢
  let initial : Labels P 9 (Inputs u v (I^t) (x^t) (y^t)) :=
    ((Labels.ordinal uu).pair (.ordinal vv)).pair (triple hi xx yy)
  apply WireNames.network _ _ up initial
  intro A ins start
  exact WireNames.calls_paid A up (grid u v).entries L (fun X p i => X (p,i))
    (fun p _ i => ins (p,i)) hl start labels (input_links L.inputs copies xp yp) (by omega)

def wide_names (hn : 513 ≤ n) (hm : M^2 ≤ n) (pos : 1 ≤ M)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k) (h : a.WideValid n d C M)
    (room : q ≤ u*v) (copies : 7 ≤ I)
    (up : 2 ≤ P) (hi : I^t ≤ P) (xx : x^t ≤ P) (yy : y^t ≤ P) (hk : k^t ≤ P)
    (hr : a.r^t ≤ P) (hu : a.u ≤ P) (hv : a.v ≤ P) (hs : a.s^t ≤ P)
    (uu : u ≤ P) (vv : v ≤ P) :
    NamedSource (a.wideSourceCode hn hm pos p s h) room P t := by
  let vec := fun z => Height (orders m) z (2^(bitCap n C))
  have hy : ∀ f ∈ a.Y, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2 := h.Y
  have hz : ∀ f ∈ a.Z, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2 := h.Z
  obtain ⟨rp,jp,_⟩ := a.wide_positive h s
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
  exact ⟨a.first_labels (ok:=vec) h.X h.pad p.positive.2.1 (jp.trans_le a.orig_le_slots)
    up hi xx yy hs copies xp yp uu vv,vr.extend (by omega),vd⟩

end ThinMatmul.BudgetTransfer.Flat.Data
