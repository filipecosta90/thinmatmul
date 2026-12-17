import RawPrepared
import RawOrders
import RawStage

/-! Render the first program on a selected catalogue entry. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxRecDepth 5000
set_option maxHeartbeats 470000
namespace ThinMatmul.BudgetTransfer
open IntegralAlgebra IntegralPlain ShortListScale SmoothOrders Layer
open GroupedCopies GroupedRect.Combine Transpose RawPort
open PowerDigits (wire block)
variable {N D I x y k m n q t d C u v M : ℕ}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def FirstSource {B : Budget} (a : Emitted B I x y k m q) (room : q ≤ u*v) (M : ℕ) :=
  FirstRun ((a.2 u v room).1).first (firstLimit M)

namespace Flat.Data
variable (a : Data I x y k m)
def firstSupply (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (size : m ≤ 2^commonBits n) (h : a.Valid n d C) (room : q ≤ u*v)
    (fit : 2^(n*q) ≤ N) (hu : u ≤ N) (hv : v ≤ N)
    (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D)
    (su : a.u ≤ regBound C D N) (sv : a.v ≤ regBound C D N) :
    FirstSource (a.sourceCode hn hc p s size h) room (firstBase C D N) := by
  obtain ⟨up,large,orig,slots,len,bands,arrays,hs,hi,xx,yy,hr,cache⟩ :=
    a.first_guard hn hc p s size h room fit hu hv sizes su sv
  let bit (z : E m) := Height (orders m) z (2^bitCap n C)
  have small := a.firstPrepared h hn hc p s bit bit h.X h.Y h.Z up large orig slots len bands
    hs hi xx yy hr cache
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
  have T := L.left hn hc p bit (test ⌊factor (overhead C) q⌋₊) edge
    (fun c i e => more hv (vy c i e)) (fun c i e => more hv (vz c i e)) bits small arrays room
  dsimp only
  generalize L.compile hn hc p bit (test ⌊factor (overhead C) q⌋₊) edge
    (fun c i e => more hv (vy c i e)) (fun c i e => more hv (vz c i e)) bits = W at T ⊢
  exact T

end Flat.Data
end ThinMatmul.BudgetTransfer


