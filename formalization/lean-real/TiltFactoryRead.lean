import TiltFactoryExtract
import SeedReaders

/-! Extract every sparse layer at its actual padding, independent
of the grade field. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

namespace ThinMatmul.BudgetTransfer.Flat.View
open IntegralAlgebra IntegralLayers Layer WindowPower WeightedScan RealScores
open ShortListScale GroupedCopies GroupedRect.Combine StoppedList Transpose
open SmoothOrders MultiTensor SingleRun Packed
open RunLoans (final paddedSlots)
variable {n d I x y k L C m r u : ℕ}

open private work_bound from SeedReaders

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
theorem packed_direct {μ M D : ℕ} {plain : Bool} {a : Three n d μ}
    (p : Packed L a plain) {w : needed n a.lists → ℕ}
    (R : Reserved n (2^maxBits n) (lengthAt n a.lists) u m w)
    (choice : PackedBranch.Group.Reader (K R.1))
    (hc : 2*(7*L+10267+2) ≤ C) (fit : final L a 0 ≤ final L a 1)
    (cap : space L n d ≤ actualCopies L a * (final L a 1 * final L a 2) * D)
    (pos : 1 ≤ D) (grow : (D:ℝ) ≤ widePad n d M)
    (v : Readers R.1 n d C (space L n d) (p.formula R choice)) (bits : v.Small)
    (bands : List (Band v.X.S ℚ)) :
    (readers D v bands).withoutMasks.extract.WideValid n d C M := by
  let T := p.formula R choice
  let ports := fun i : Fin T.terms => (v.X.port i,v.Y.port i,v.Z.port i)
  have paid := p.path.built.spare_size R p.paid p.path.matchJobs
    (le_trans (by decide) p.enough) choice
  have ge := p.path.built.hn
  have hd : 1 ≤ d := le_trans (phi_bounds ge).1
    (by simpa [Φ,BlockVariance.sigma,Nat.mul_assoc] using p.path.built.hd)
  obtain ⟨size,work⟩ := work_bound hc hd fit paid v.work
  have valid := fun i j o => PackedFourier.contract (hom R.1) T ports i j o
    _ _ _ (v.X.correct i) (v.Y.correct j) (v.Z.correct o)
  have pad : v.X.layout.slots.size ≤ v.X.layout.orig.size * D := by
    rw [v.X.orig]
    exact v.X.slots.trans cap
  let f : Seed n d (actualCopies L a) (final L a 1) (final L a 2) (final L a 0) C m (C*n) (widePad n d M) :=
    { hm := R.1, J := v.X.J, S := v.X.S, U := v.Y.S, V := v.Z.S,
      r := T.terms, P := v.X.P, Q := v.Y.P, B := v.Z.P, D := D,
      layout := v.X.layout, rightSlots := v.Y.slots, outputSlots := v.Z.slots,
      right_nd := v.Y.nd, output_nd := v.Z.nd,
      X := v.X.X, Y := v.Y.X, Z := v.Z.X,
      key := v.X.key, loadY := v.Y.load, loadZ := v.Z.load, ports := ports,
      valid := valid, bands := v.X.bands, covers := v.X.covers, last := v.X.last,
      pad := pad, fits := v.X.orig.le, growth := grow, positive := pos,
      grades := v.X.grades, fan := v.X.fan, steps := v.X.steps, weight := v.X.weight,
      size := size, work := work }
  exact direct_valid f ⟨bits.first,bits.right,bits.output,bits.scale⟩ le_rfl

end ThinMatmul.BudgetTransfer.Flat.View
