import SeedView
import PackedRows

/-! Certify exactly the exported view of any family of sparse readers. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer.Flat

def Data.Represented {I x y k m : ℕ} (v : Data I x y k m) (n d C : ℕ) :=
  ∃ w : FixedSeed n d I x y k C m, v = Number.extract w

theorem Data.Represented.valid {n d C I x y k m : ℕ} {v : Data I x y k m}
    (h : v.Represented n d C) : v.Valid n d C := by
  obtain ⟨w,rfl⟩ := h
  exact Number.valid w

end ThinMatmul.BudgetTransfer.Flat

namespace ThinMatmul.BudgetTransfer.Flat.View
open IntegralAlgebra IntegralLayers Layer WindowPower WeightedScan RealScores
open ShortListScale GroupedCopies GroupedRect.Combine StoppedList Transpose
open SmoothOrders MultiTensor SingleRun Packed
open RunLoans (final paddedSlots)
variable {n d I x y k L C m r u : ℕ}

def readers {hm : 0 < m} {T : Rank (OuterBlocks.simultaneous (K hm) I x y k)} {D' : ℕ}
    (D : ℕ) (v : Readers hm n d C D' T) (bands : List (Band v.X.S ℚ)) :
    View I x y k m where
  hm := hm
  J := v.X.J
  S := v.X.S
  U := v.Y.S
  V := v.Z.S
  r := T.terms
  P := v.X.P
  Q := v.Y.P
  B := v.Z.P
  D := D
  layout := v.X.layout
  rightSlots := v.Y.slots
  outputSlots := v.Z.slots
  right_nd := v.Y.nd
  output_nd := v.Z.nd
  X := v.X.X
  Y := v.Y.X
  Z := v.Z.X
  key := v.X.key
  loadY := v.Y.load
  loadZ := v.Z.load
  ports := fun i => (v.X.port i,v.Y.port i,v.Z.port i)
  bands := bands

private theorem work_bound {Y Z : ℕ}
    (hc : 2*(7*L+10267+2) ≤ C) (hd : 1 ≤ d) (fit : k ≤ x)
    (size : (r:ℝ) ≤ area I x y * factor (7*L+10267) d)
    (h : ((Y+Z:ℕ):ℝ) ≤ r*factor (C/2) d) :
    (r:ℝ) ≤ area I x y * factor C d ∧
    ((I*(y*k)+Y:ℕ):ℝ) + ((r+Z:ℕ):ℝ) ≤ area I x y * factor C d := by
  let A : ℝ := 7*L+10267
  let B : ℝ := A+C/2
  have ok : B+2 ≤ C := by
    have : 2*(7*(L:ℝ)+10267+2) ≤ C := by exact_mod_cast hc
    unfold B A
    linarith
  have right : (r:ℝ)*factor (C/2) d ≤ area I x y * factor B d := by
    rw [show B = A+C/2 from rfl,add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right size nonneg
  have rle : (r:ℝ) ≤ area I x y * factor B d :=
    size.trans (mul_le_mul_of_nonneg_left (raise_cost (by unfold B A; linarith [Nat.cast_nonneg (α:=ℝ) C]) _) area_pos)
  have one' : 1 ≤ factor B d := one (by unfold B A; positivity) _
  have inputs : (I:ℝ)*(y*(k:ℝ)) ≤ area I x y * factor B d := by
    refine le_trans ?_ (le_mul_of_one_le_right area_pos one')
    unfold area
    rw [mul_comm (y:ℝ)]
    gcongr
  have top : 4*(area I x y * factor B d) ≤ area I x y * factor C d := by
    have le : (4:ℝ) ≤ factor 2 d := by
      have h2 : (2:ℝ) ≤ 2*(d:ℝ) := by linarith [show (1:ℝ) ≤ d by exact_mod_cast hd]
      have q := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h2
      norm_num at q
      exact q
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (raise_cost ok d) area_pos)
    rw [add B 2,mul_comm 4,← mul_assoc]
    exact mul_le_mul_of_nonneg_left le (mul_nonneg area_pos nonneg)
  push_cast at h ⊢
  constructor <;> linarith [mul_nonneg (area_pos (I:=I) (x:=x) (y:=y)) (nonneg (A:=B) (n:=d))]


set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
theorem packed_seed {μ D : ℕ} {plain : Bool} {a : Three n d μ}
    (p : Packed L a plain) {w : needed n a.lists → ℕ}
    (R : Reserved n (2^maxBits n) (lengthAt n a.lists) u m w)
    (choice : PackedBranch.Group.Reader (K R.1))
    (hc : 2*(7*L+10267+2) ≤ C) (fit : final L a 0 ≤ final L a 1)
    (cap : space L n d ≤ actualCopies L a * (final L a 1 * final L a 2) * D)
    (pos : 1 ≤ D) (grow : (D:ℝ) ≤ Real.exp ((C:ℝ)*Φ n))
    (v : Readers R.1 n d C (space L n d) (p.formula R choice)) (bits : v.Small)
    (bands : List (Band v.X.S ℚ)) (ok : v.X.bands = bands.map RationalStop.real) :
    (readers D v bands).extract.Represented n d C := by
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
  let f : Seed n d (actualCopies L a) (final L a 1) (final L a 2) (final L a 0) C m  :=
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
  exact ⟨⟨f,⟨bits.first,bits.right,bits.output,bits.scale⟩,bands,ok⟩,rfl⟩

end ThinMatmul.BudgetTransfer.Flat.View
