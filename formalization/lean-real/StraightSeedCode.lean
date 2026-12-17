import StraightSeed
import RationalGrades

/-! Emit all three concrete networks over the cleared algebra from a single
seed. A rational grade list is the only duplicate representation needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

namespace ThinMatmul.BudgetTransfer
open ShortListScale IntegralLayers IntegralAlgebra IntegralPlain SmoothOrders
open GroupedCopies GroupedRect.Combine
open Aspect.Scale (charges)
variable {I x y k m n q t d C : ℕ}

def Emitted (B : Budget) (I x y z m q : ℕ) :=
  Σ S : Source B I x y z m, ∀ u v : ℕ, q ≤ u*v → {N : Batch S.list u v // S.Good N}

namespace Seed
variable (a : Seed n d I x y k C m)
def sourceCode (bs : List (WindowPower.Band a.S ℚ))
    (agrees : a.bands = bs.map RationalStop.real) (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (size : m ≤ 2^commonBits n) (h : a.Small) :
    Emitted (limits n q (I^t) (x^t) (y^t) (overhead C))
      (I^t) (x^t) (y^t) (k^t) m q := by
  let bit (b : ℕ) (z : E m) := Height (orders m) z (2^b)
  obtain ⟨L,edge,vr,vd,ok⟩ := a.prepareCode bs agrees hn hc p s (bit (bitCap n C)) (bit (bitCap n C)) h.X h.Y h.Z
  obtain ⟨hl,hv,hp,he⟩ := bit_cost hn p L.depth
  have more {i j : ℕ} {z : E m} (le : i ≤ j) (w : bit i z) : bit j z :=
    w.weaken (Nat.pow_le_pow_right (by decide) le)
  have bits : ∀ j, bit ⌊factor (overhead C) q⌋₊ (L.table.scalar L.fs.length j) := by
    rw [← L.table_cast]
    intro j
    exact more hp (scalar_bits a.hm size L.layout L.fs (L.bands.map RationalStop.real)
      L.ports n (Stage.rate n d) edge j)
  have cost := L.compile hn hc p (bit (bitCap n C)) (bit ⌊factor (overhead C) q⌋₊) edge
    (fun c i e => more hv (vr c i e)) (fun c i e => more hv (vd c i e)) bits
  have up (l : ℕ) : factor (allowance (3*C+2)) l ≤ factor (overhead C) l :=
    raise_cost (by unfold overhead; linarith) _
  have ar := area_pos (I:=I^t) (x:=x^t) (y:=y^t)
  let networks : ∀ u v : ℕ, q ≤ u*v → {N : Batch L.formula u v //
      CoordinateBatchHeight.Heights (tower m).D N (limits n q (I^t) (x^t) (y^t) (overhead C)).leftBits (limits n q (I^t) (x^t) (y^t) (overhead C)).rightBits (limits n q (I^t) (x^t) (y^t) (overhead C)).outputBits ∧
      N.first.cost ≤ (limits n q (I^t) (x^t) (y^t) (overhead C)).first u v ∧ N.right.cost ≤ (limits n q (I^t) (x^t) (y^t) (overhead C)).right ∧ N.decode.cost ≤ (limits n q (I^t) (x^t) (y^t) (overhead C)).decode} := by
    intro u v room
    obtain ⟨N,l,r,o,bill,vec⟩ := cost.networks u v room
    have upper := vec.trans (mul_le_mul_of_nonneg_left (up _) ar)
    refine ⟨N,⟨fun c i e => more hl (l c i e),r,o⟩,?_,?_,?_⟩
    · exact Nat.le_floor (bill.trans (mul_le_mul_of_nonneg_left (up _)
        (mul_nonneg (by positivity) ar)))
    · exact Nat.le_floor ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans upper)
    · exact Nat.le_floor ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans upper)

  refine ⟨⟨_,_,(charges a.X + charges a.Y + charges a.Z)*t,?_,?_,(Nat.mul_le_mul_right t h.scale).trans he,
    L.formula,ok,fun u v room => ⟨(networks u v room).1,(networks u v room).2⟩⟩,networks⟩
  · exact Nat.le_floor (cost.terms.trans (mul_le_mul_of_nonneg_left (up q) ar))
  · exact Nat.le_floor (cost.extra.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (up _) ar) saving_pos))

include a in
theorem has_sourceCode (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (size : m ≤ 2^commonBits n) (h : a.Small) :
    Nonempty (Emitted (limits n q (I^t) (x^t) (y^t) (overhead C))
      (I^t) (x^t) (y^t) (k^t) m q) := by
  obtain ⟨bs,agrees⟩ := RationalStop.seed a
  exact ⟨a.sourceCode bs agrees hn hc p s size h⟩

end Seed
end ThinMatmul.BudgetTransfer
