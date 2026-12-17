import ThinMatmul.ReaderResidueRound

/-!
# The region returned by a split

On the diagonal the returning branch is the current digit class.
The active slots are reindexed into the child coordinates by the
bijections for the two swaps. Their previous chart is retained on
the ambient part. This is the input for any subsequent split.
-/

namespace ThinMatmul.ReaderResidue
open ThinMatmul.ReaderSwap
variable {N m n v : Nat} {D : Digits N m} {k : Fin m}

theorem next_bound (hN : 4 ≤ N) (hn : 0 < n) (s b : Bool) (dv : width s b n ∣ v)
    (sv : v ≤ 2*N^93) : next s b n v ≤ N^94 := by
  have up : next s b n v ≤ 2*v := by
    have h := growth dv
    split at h
    · omega
    · apply Nat.le_of_mul_le_mul_right _ hn
      rw [h,Nat.mul_comm 2 v,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
  have le := Nat.mul_le_mul_right (N^93) hN
  rw [← Nat.pow_succ'] at le
  change 4*N^93 ≤ N^94 at le
  omega

def childLength (s b : Bool) (n : Nat) := if b then a1 s n else n

theorem child_le (s b : Bool) (n : Nat) : childLength s b n ≤ n+1 := by
  unfold childLength
  split
  · exact rows _ _
  · omega

namespace Active
variable (a : Active D k)

def Fits (b : Bool) := next (D.second k) b (D.n k) a.shape.v ≤ N^94

def child (b : Bool) (fit : a.Fits b) : Shape N where
  d := a.shape.d
  L := childLength (D.second k) b (D.n k) * a.site.h
  v := next (D.second k) b (D.n k) a.shape.v
  w := a.shape.w
  positive := a.shape.positive
  t := if b then a.shape.t.rev else a.shape.t
  length := by
    have e := a.shape.length
    rw [a.site.len] at e
    exact Nat.le_trans (Nat.mul_le_mul_right _ (child_le _ _ _)) e
  first := fit
  second := a.shape.second

def returns (b : Bool) (fit : a.Fits b) :
    Iso a.shape.Point (a.child b fit).Point := by
  change Iso (Slot a.shape.positive a.shape.t a.shape.v a.shape.w a.shape.L) _
  rw [a.site.len]
  cases b with
  | false =>
    exact ordinaryReturn (D.second k) (D.pos k) _ a.site.positive a.site.div
      a.shape.t a.shape.w (a.site.ready false)
  | true =>
    exact exchangeReturn (D.second k) (D.pos k) _ a.site.positive a.site.div
      a.shape.t a.shape.w (a.site.ready true)

end Active

structure Safe (D : Digits N m) (k : Fin m) extends Choice D k where
  fits : ∀ b, toChoice.active.Fits b

namespace Safe
variable (s : Safe D k)

def ofSmall (hN : 4 ≤ N) (c : Choice D k) (hv : c.activeSize ≤ 2*N^93) : Safe D k :=
  ⟨c,fun b => next_bound hN (D.pos k) (D.second k) b (c.active.site.ready b)
    (Nat.le_trans c.tail_bound.1 hv)⟩

def child (b : Bool) := s.toChoice.active.child b (s.fits b)

def chart (b : Bool) : Chart (s.child b).Point s.base.Point :=
  (Chart.ofIso (s.toChoice.active.returns b (s.fits b)).inverse).thenDo s.toChoice.chart

theorem put_returned (b : Bool) (j : s.toChoice.active.shape.Point) :
    (s.chart b).put ((s.toChoice.active.returns b (s.fits b)).run j) =
      s.toChoice.chart.put j := congrArg s.toChoice.chart.put
    ((s.toChoice.active.returns b (s.fits b)).left j)

theorem tail_inactive (b : Bool) (j : s.base.Point)
    (idle : rounded (D.second k) (D.n k) s.toChoice.activeSize ≤ s.toChoice.axis j) :
    (s.chart b).get j = none := by
  simp [chart,Chart.thenDo,(s.toChoice.outside j).mpr idle]
  rfl

end Safe

end ThinMatmul.ReaderResidue
