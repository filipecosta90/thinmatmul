import StraightSourceDebitStage
import StraightAlgebraDebitSource

/-! Length of the exact algebra programs fed into coordinate
projection by the finite-book compiler. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 235000
namespace ThinMatmul.BudgetTransfer
open IntegralAlgebra IntegralPlain ShortListScale SmoothOrders Layer
open GroupedCopies GroupedRect.Combine Transpose SourceDebit
open PowerDigits (wire block)
variable {I x y k m n q t d C u v : ℕ}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def StoppedCode.ports_small {K : Type} [Lean.Grind.CommRing K]
    (s : StoppedCode K n q d t I x y k C) := compact s.right ∧ compact s.decode

def compactSource {B : Budget} (a : Emitted B I x y k m q) (room : q ≤ u*v) :=
  SparseSource ((a.2 u v room).1)

namespace Flat.Data
variable (a : Data I x y k m)
theorem prepared (h : a.Valid n d C) (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (left vec : E m → Prop)
    (hx : ∀ f ∈ a.X, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, left e.2)
    (hy : ∀ f ∈ a.Y, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2)
    (hz : ∀ f ∈ a.Z, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2) :
    (a.prepareCode h hn hc p s left vec hx hy hz).val.ports_small := by
  let R := Sparse.vector (GroupedRect.Combine.blocks I y k) blocks_nd a.rightSlots a.right_nd
    a.Y a.loadY (fun w => (a.ports w).2.1)
  let Z := Sparse.vector (GroupedRect.Combine.blocks I x k) blocks_nd a.outputSlots a.output_nd
    a.Z a.loadZ (fun w => (a.ports w).2.2)
  have vr := SourceDebit.powered (wire a.r) (block I y k) a.rightCode R
    (Sparse.allowed vec a.rightSlots false _ hy) (Sparse.forward _ _ _ _ _ _ _) t
    (SourceDebit.vector _ _ _ _ _ _ _)
  have vd := SourceDebit.powered (block I x k) (wire a.r) a.outputCode Z.transpose
    (PathBatch.trans_allowed Z (Sparse.allowed vec a.outputSlots false _ hz))
    (Sparse.reverse_leg _ _ _ _ _ _ _) t
    (transposed (SourceDebit.vector _ _ _ _ _ _ _))
  exact ⟨vr,vd⟩

theorem raw (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (size : m ≤ 2^commonBits n) (h : a.Valid n d C) (room : q ≤ u*v) :
    compactSource (a.sourceCode hn hc p s size h) room := by
  let bit (z : E m) := Height (orders m) z (2^bitCap n C)
  have small := a.prepared h hn hc p s bit bit h.X h.Y h.Z
  unfold sourceCode
  dsimp (config := {iota := false, proj := false}) only [bit] at small ⊢
  generalize a.prepareCode h hn hc p s bit bit h.X h.Y h.Z = T at small ⊢
  obtain ⟨L,edge,vy,vz,ok⟩ := T
  let test (b : ℕ) (z : E m) := Height (orders m) z (2^b)
  obtain ⟨hl,hv,hp,he⟩ := bit_cost hn p L.depth
  have more {i j : ℕ} {z : E m} (le : i ≤ j) (w : test i z) : test j z :=
    w.weaken (Nat.pow_le_pow_right (by decide) le)
  have bits : ∀ j, test ⌊factor (overhead C) q⌋₊ (L.table.scalar L.fs.length j) := by
    rw [← L.table_cast]
    intro j
    exact more hp (scalar_bits h.hm size L.layout L.fs (L.bands.map RationalStop.real)
      L.ports n (Stage.rate n d) edge j)
  have T := L.sparse_source hn hc p bit (test ⌊factor (overhead C) q⌋₊) edge
    (fun c i e => more hv (vy c i e)) (fun c i e => more hv (vz c i e)) bits small.1 small.2 room
  dsimp only
  generalize L.compile hn hc p bit (test ⌊factor (overhead C) q⌋₊) edge
    (fun c i e => more hv (vy c i e)) (fun c i e => more hv (vz c i e)) bits = W at T ⊢
  exact T

end Flat.Data
end ThinMatmul.BudgetTransfer
