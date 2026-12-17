import ThreeRun

/-!
# The sparse evaluation step after packing

Fix the concrete rank before asking how to compute its three sets of
rows. A different change of basis within a block is allowed, provided
it gives a valid tree for that block. The cost of the two vector maps
is compared directly with the number of rank terms.
-/
namespace ThinMatmul.BudgetTransfer
open IntegralAlgebra IntegralLayers Layer WindowPower WeightedScan RealScores
open ShortListScale GroupedCopies GroupedRect.Combine StoppedList Transpose
open SmoothOrders MultiTensor SingleRun
open RunLoans (final paddedSlots)
noncomputable section
variable {n d I x y k L C m r : ℕ} {a : Three n d 0}

structure First (hm : 0 < m) (n d C D I x y r : ℕ)
    (rows : Input I x y → Fin r → K hm) (W : ℕ := C*n) where
  J : Type
  S : Type
  [dj : DecidableEq J]
  [ds : DecidableEq S]
  P : ℕ
  layout : Unpadded.Layout J S
  key : J → Option (Input I x y)
  X : StepList hm S P
  port : Fin r → S
  correct : ∀ i w, Layer.run (raw X)
    ((extension hm).h.map ∘ PowerDigits.start layout key i) (port w) = rows i w
  orig : layout.orig.size = I*(x*y)
  slots : layout.slots.size ≤ D
  bands : List (Band S ℝ)
  covers : Covered (raw X) bands
  last : ∀ b ∈ bands, b.hi ≤ X.length
  grades : ∀ b ∈ bands, GradeLaw n d C b layout.slots.entries
  fan : P ≤ n^C
  steps : X.length ≤ n^C
  weight : budget bands*Population.ell n ≤ W

structure Side (hm : 0 < m) (A : Type) (r : ℕ) (rows : A → Fin r → K hm) where
  S : Type
  [ds : DecidableEq S]
  slots : Schedule S
  nd : slots.entries.Nodup
  P : ℕ
  X : StepList hm S P
  load : A → S
  port : Fin r → S
  correct : ∀ i w, Layer.run (raw X)
    ((extension hm).h.map ∘ basis (load i)) (port w) = rows i w

attribute [instance] First.dj First.ds Side.ds

structure Readers (hm : 0 < m) (n d C D : ℕ)
    (R : Rank (OuterBlocks.simultaneous (K hm) I x y k)) (W : ℕ := C*n) where
  X : First hm n d C D I x y R.terms (fun i w => R.formula.maps.left i (R.wires.get w)) W
  Y : Side hm (Input I y k) R.terms (fun i w => R.formula.maps.right i (R.wires.get w))
  Z : Side hm (Input I x k) R.terms (fun i w => R.formula.maps.out i (R.wires.get w))
  work : ((Sparse.vectorCost Y.slots Y.P Y.X.length +
    Sparse.vectorCost Z.slots Z.P Z.X.length:ℕ):ℝ) ≤ R.terms*factor (C/2) d

structure Readers.Small {hm : 0 < m} {D W : ℕ}
    {R : Rank (OuterBlocks.simultaneous (K hm) I x y k)} (v : Readers hm n d C D R W) : Prop where
  first : ∀ f ∈ cleared v.X.X, EdgeBits m (bitCap n C) f
  right : ∀ f ∈ cleared v.Y.X, EdgeBits m (bitCap n C) f
  output : ∀ f ∈ cleared v.Z.X, EdgeBits m (bitCap n C) f
  scale : total v.X.X v.Y.X v.Z.X ≤ bitCap n C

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


private theorem growth (hC : 20002 ≤ C) :
    ((2^(20002*Φ n):ℕ):ℝ) ≤ Real.exp ((C:ℝ)*Φ n) := by
  rw [← Real.log_le_iff_le_exp (by positivity),Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have e : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have f : (20002:ℝ) ≤ C := by exact_mod_cast hC
  push_cast
  exact (mul_le_of_le_one_right (by positivity) e).trans (mul_le_mul_of_nonneg_right f (by positivity))

private theorem constant_lower (h : 2*(7*L+10267+2) ≤ C) : 20002 ≤ C :=
  le_trans (by decide : 20002 ≤ 2*(0+10267+2))
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.zero_le (7*L)) _) _)).trans h)

namespace Packed
variable (p : Packed L a) {u : ℕ} {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) u m w)
  (choice : PackedBranch.Group.Reader (K R.1))

def formula {μ : ℕ} {plain : Bool} {a : Three n d μ} (p : Packed L a plain)
    {w : needed n a.lists → ℕ}
    (R : Reserved n (2^maxBits n) (lengthAt n a.lists) u m w)
    (choice : PackedBranch.Group.Reader (K R.1)) :=
  p.path.built.spare_rank R p.paid p.path.matchJobs (le_trans (by decide) p.enough) choice

def space (L n d : ℕ) := paddedSlots L n d (reservation n (2^n))

include p in
theorem capacity : space L n d ≤ actualCopies L a * (final L a 1 * final L a 2) * 2^(20002*Φ n) := by
  rw [← Nat.mul_assoc]
  apply p.pad
  unfold reservation
  rw [Nat.mul_add,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_left (Nat.mul_div_le _ _) _

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
theorem seed_with {μ W D : ℕ} {plain : Bool} {a : Three n d μ} {limit : ℝ}
    (p : Packed L a plain) {w : needed n a.lists → ℕ}
    (R : Reserved n (2^maxBits n) (lengthAt n a.lists) u m w)
    (choice : PackedBranch.Group.Reader (K R.1))
    (hc : 2*(7*L+10267+2) ≤ C) (fit : final L a 0 ≤ final L a 1)
    (cap : space L n d ≤ actualCopies L a * (final L a 1 * final L a 2) * D)
    (pos : 1 ≤ D) (grow : (D:ℝ) ≤ limit)
    (v : Readers R.1 n d C (space L n d) (p.formula R choice) W) (bits : v.Small) :
    ∃ f : Seed n d (actualCopies L a) (final L a 1) (final L a 2) (final L a 0) C m W limit,
      f.Small := by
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
  let f : Seed n d (actualCopies L a) (final L a 1) (final L a 2) (final L a 0) C m W limit :=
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
  exact ⟨f,bits.first,bits.right,bits.output,bits.scale⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
theorem seed {W : ℕ} (hc : 2*(7*L+10267+2) ≤ C) (large : 2*(3*(2*L)+2+1) ≤ n)
    (v : Readers R.1 n d C (space L n d) (p.formula R choice) W) (bits : v.Small) :
    ∃ f : Seed n d (actualCopies L a) (final L a 1) (final L a 2) (final L a 0) C m W,
      f.Small := by
  have s : Dots n d (final L a 1) (final L a 2) (final L a 0) ((2*L:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]; exact p.dots
  have fit := Dots.fit_side large s.xp s.kp s.rows s.width
  exact p.seed_with R choice hc fit p.capacity (Nat.two_pow_pos _) (growth (constant_lower hc)) v bits
end Packed


/-- It suffices to compile the rows for one packed layout on the
given trace. The block reader may use different coordinates from the
direct rank proof. No condition here asks for dot estimates or a
tensor identity for the entire program. -/
def SparseAt (weight : ℕ → ℕ → ℕ) : Prop :=
  ∃ L C N : ℕ, 184801 ≤ L ∧ 2*(7*L+10267+2) ≤ C ∧
    ∀ n ≥ N, ∀ hn : 513 ≤ n, ∀ d, Φ n ≤ d → d ≤ n^5 →
    ∀ z, let a := traces hn d z
         Nonempty (Packed L a) → ∃ b : Packed L a,
          ∀ (p : choices n) (m : ℕ) (w : needed n a.lists → ℕ),
          ∀ R : Reserved n (2^maxBits n) (lengthAt n a.lists) p.val m w,
          m ≤ 2^commonBits n →
          (let f := charge (paddedAt w)
           ((transforms n a.lists).map f).sum + 2*d*(f (2^n)+f (2^(n+1))) ≤ 11620*(n*d)) →
          ∃ reader, ∃ v : Readers R.1 n d C (Packed.space L n d) (b.formula R reader) (weight n C), v.Small

def SparseEvaluation : Prop := SparseAt (fun n C => C*n)

theorem construction_at {weight : ℕ → ℕ → ℕ} (h : SparseAt weight) :
    ConstructionAt weight := by
  obtain ⟨L,C,N,hL,hC,supply⟩ := h
  obtain ⟨M,make⟩ := packing hL
  refine ⟨L,C,max (max M N) (2*(3*(2*L)+2+1)),le_trans (by decide) hL,
    le_trans (Nat.mul_le_mul_left _ (by omega : L ≤ 7*L+10267+2)) hC,?_⟩
  intro n hn ge d hd hu
  obtain ⟨z,P⟩ := make n (by omega) ge d hd hu
  obtain ⟨b,implement⟩ := supply n (by omega) ge d hd hu z P
  let a := traces ge d z
  refine ⟨final L a 1,final L a 2,final L a 0,z,?_,?_⟩
  · have s := b.dots
    have le : 2*(L:ℝ) ≤ C := by
      exact_mod_cast (le_trans (Nat.mul_le_mul_left _ (by omega : L ≤ 7*L+10267+2)) hC)
    have u := mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α:=ℝ) d)
    exact ⟨s.xp,s.yp,s.kp,s.rows.trans u,s.cols.trans u,s.width.trans u⟩
  · intro p m w R hm hw
    obtain ⟨reader,v,bits⟩ := implement p m w R hm hw
    exact b.seed R reader hC (le_of_max_le_right hn) v bits

theorem construction_of_readers (h : SparseEvaluation) : Construction :=
  construction_at (weight:=fun n C => C*n) h

end
end ThinMatmul.BudgetTransfer
