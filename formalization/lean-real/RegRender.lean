import RegProof

/-! Length of the exact algebra programs fed into coordinate
projection by the finite-book compiler. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxRecDepth 5000
set_option maxHeartbeats 235000
namespace ThinMatmul.BudgetTransfer
open IntegralAlgebra IntegralPlain ShortListScale SmoothOrders Layer
open GroupedCopies GroupedRect.Combine Transpose WireNames
open PowerDigits (wire block)
variable {I x y k m n q t d C u v M : ℕ}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

namespace Flat.Data
variable (a : Data I x y k m)
def rawNames (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (size : m ≤ 2^commonBits n) (h : a.Valid n d C) (room : q ≤ u*v)
    (up : 2 ≤ M) (hi : I^t ≤ M) (xx : x^t ≤ M) (yy : y^t ≤ M) (hk : k^t ≤ M)
    (bu : u ≤ M) (bv : v ≤ M) (hr : a.r^t ≤ M) (hs : a.s ≤ M) (hu : a.u ≤ M)
    (hv : a.v ≤ M) (pc : 2304*t ≤ M) (prods : (a.sourceCode hn hc p s size h).1.products ≤ M) :
    NamedSource (a.sourceCode hn hc p s size h) room M t := by
  let bit (z : E m) := Height (orders m) z (2^bitCap n C)
  have small := a.preparedNames h hn hc p s bit bit h.X h.Y h.Z up hi xx yy hk hr hs hu hv
  let input := ((Labels.ordinal bu).pair (.ordinal bv)).pair (triple hi xx yy)
  unfold sourceCode at prods ⊢
  dsimp (config := {iota := false, proj := false}) only [bit] at small prods ⊢
  generalize a.prepareCode h hn hc p s bit bit h.X h.Y h.Z = T at small prods ⊢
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
  have T := L.names hn hc p bit (test ⌊factor (overhead C) q⌋₊) edge
    (fun c i e => more hv (vy c i e)) (fun c i e => more hv (vz c i e)) bits up small.slot small.inpos input pc small.right small.out prods room
  dsimp only
  generalize L.compile hn hc p bit (test ⌊factor (overhead C) q⌋₊) edge
    (fun c i e => more hv (vy c i e)) (fun c i e => more hv (vz c i e)) bits = W at T ⊢
  exact T

end Flat.Data
end ThinMatmul.BudgetTransfer
