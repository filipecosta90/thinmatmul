import RawBaseInputs
set_option cleanup.letToHave false

/-! First-leg inputs from the actual finite table. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 235000
namespace ThinMatmul.BudgetTransfer
open IntegralAlgebra IntegralPlain ShortListScale SmoothOrders Layer
open GroupedCopies GroupedRect.Combine Transpose RawPort WindowPower StoppedList
open PowerDigits (wire block)
variable {I x y k m n q t d C u v M : ℕ}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

namespace Flat.Data
variable (a : Data I x y k m)
def firstPrepared (h : a.Valid n d C) (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (left vec : E m → Prop)
    (hx : ∀ f ∈ a.X, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, left e.2)
    (hy : ∀ f ∈ a.Y, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2)
    (hz : ∀ f ∈ a.Z, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2)
    (up : 2 ≤ M) (large : 2304*t ≤ M)
    (orig : a.j^t ≤ M) (slots : a.s^t ≤ M) (length : a.X.length ≤ M)
    (bands : a.bs.length ≤ M) (hs : a.s ≤ M)
    (hi : I^t ≤ M) (xx : x^t ≤ M) (yy : y^t ≤ M) (hr : a.r^t ≤ M)
    (cache : (cacheSlots a.bs a.layout.slots t (ratio n d) n).length ≤ M) :
    BaseInputs (a.prepareCode h hn hc p s left vec hx hy hz).val M := by
  obtain ⟨fx,fy⟩ := le_min_iff.mp s.fits
  let dummy : Input (I^t) (x^t) (y^t) :=
    (⟨0,pow_pos s.copies _⟩,⟨0,pow_pos (s.nonempty.trans_le fx) _⟩,
      ⟨0,pow_pos (s.nonempty.trans_le fy) _⟩)
  have ct : t ≤ M := (Nat.le_mul_of_pos_left t (by decide : 0 < 2304)).trans large
  have j : a.layout.orig.size^t ≤ M := by simpa only [layout,Schedule.size_fin] using orig
  have s' : a.layout.slots.size^t ≤ M := by simpa only [layout,Schedule.size_fin] using slots
  exact ⟨up,large,j,s',length,bands,fun level => a.prefixCode level hs (a.slots_positive h s),
    a.wiringKey p h s ct hi xx yy hr hs dummy,cache⟩

end Flat.Data
end ThinMatmul.BudgetTransfer
