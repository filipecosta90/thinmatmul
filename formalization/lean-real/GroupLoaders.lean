import RootCompletion
import RootLeft
import PackedStart

/-! Reducing the cost problem to the packed groups. This uses the
specific initial root programs on all three legs. -/
namespace ThinMatmul.BudgetTransfer
open IntegralAlgebra IntegralLayers Layer WindowPower WeightedScan RealScores
open ShortListScale GroupedCopies GroupedRect.Combine StoppedList Transpose
open SmoothOrders SingleRun
open RunLoans (final)
open IntegralAlgebra.Initial (matrixRows MatrixSlot)
noncomputable section
variable {μ : ℕ} {plain : Bool}
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d L C m : ℕ} {a : Three n d μ}

private theorem double {x y b : ℕ} (hx : x ≤ b^(C/2)) (hy : y ≤ b^(C/2))
    (hc : 2 ≤ C) (hb : 2 ≤ b) : x+y ≤ b^C := by
  have h := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : C/2+1 ≤ C)
  rw [pow_succ] at h
  have k := Nat.mul_le_mul_left (b^(C/2)) hb
  omega

private theorem double_cap {x y : ℕ} (hx : x ≤ bitCap n (C/2)) (hy : y ≤ bitCap n (C/2))
    (hc : 2 ≤ C) (hn : 513 ≤ n) : x+y ≤ bitCap n C := by
  have pos : 0 < Φ n := Nat.mul_pos (by omega) (by
    have := (BlockVariance.parameters hn).1
    unfold BlockVariance.sigma
    exact Nat.mul_pos (by have := Population.mesh_size (n:=n) (by omega); omega) (Population.ell_pos _))
  have h : (C/2)*Φ n+1 ≤ C*Φ n :=
    (Nat.add_le_add_left pos _).trans ((Nat.succ_mul _ _).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega)))
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [pow_succ] at e
  unfold bitCap at *
  omega

namespace Packed
variable (b : Packed L a plain) {p : ℕ} {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (choice : PackedBranch.Group.Reader (K R.1))

include b in
theorem big : 10504 ≤ L := le_trans (by decide) b.enough

def dataX (i : Input (actualCopies L a) (final L a 1) (final L a 2)) :=
  b.path.built.bodyX R b.paid b.path.matchJobs b.big i choice

def dataY :=
  Parallel.load (b.path.built.restored b.big)
    (fun z => b.path.built.bodyY R b.paid b.path.matchJobs z choice)

def dataZ :=
  Parallel.load (b.path.built.restored b.big)
    (fun z => b.path.built.bodyZ R b.paid b.path.matchJobs z choice)

/-- Only the packed groups occur in the execution equations below.
The input positions, three root transforms and output ports are fixed. -/
structure Loaders (C : ℕ) (W : ℕ := C/2*n) where
  X : Graded R.1 n d C (n^C) (matrixRows L n d)
  load : ∀ i, Layer.run (raw X.fs) (MultiTensor.delta (b.layout.place i)) = b.dataX R choice i
  Y : VectorLoad R.1 _ _ (b.dataY R choice) (Prepared.cap n)
  Z : VectorLoad R.1 _ _ (b.dataZ R choice) (Prepared.cap n)
  steps : X.fs.length ≤ n^(C/2)
  grade : budget X.bs * Population.ell n ≤ W
  work : ((Y.cost d + Z.cost d : ℕ) : ℝ) ≤ (b.formula R choice).terms * factor (C/2) d
  first : X.Small (bitCap n C)
  right : ∀ f ∈ cleared Y.program, EdgeBits m (bitCap n C) f
  output : ∀ f ∈ cleared Z.program, EdgeBits m (bitCap n C) f
  scale : total X.fs Y.program Z.program ≤ bitCap n (C/2)

variable {b R choice}
namespace Loaders
variable {W : ℕ} (v : Loaders b R choice C W)

def matrix : MatrixLoad R.1 n d L C (actualCopies L a) (final L a 1) (final L a 2) (b.dataX R choice) where
  J := Input (actualCopies L a) (final L a 1) (final L a 2)
  layout := b.layout
  orig := b.layout_orig
  slots := b.layout_rows
  key := some
  program := v.X
  correct i := by erw [b.layout_start R.1 i]; exact v.load i

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
include v in
theorem readers_at {W' : ℕ} (hc : 220 ≤ C) (totalWeight : W + C/2*n ≤ W') :
    ∃ q : Readers R.1 n d C (space L n d) (b.formula R choice) W', q.Small := by
  let g := b.path.built
  let F := b.formula R choice
  let V := Prepared.vectors R L b.roots
  let f := Initial.finalSteps R L C (by omega) g.hn g.hu
  let dst := g.vectorPort R b.paid b.path.matchJobs b.big choice
  have hn := g.hn
  obtain ⟨fan,dep,wt,pow,hf⟩ := Initial.final_cost (L:=L) a hn g.hm g.hd g.hu
    (show 110 ≤ C/2 by omega) R
  have vc := g.spare_vector_cost R b.paid b.path.matchJobs b.big choice
  have len : V.length = 2*d := vc.2.1
  have ve : exponent V = 0 := vc.2.2.1
  have vb : ∀ u ∈ cleared V, EdgeBits m 0 u := vc.2.2.2.1
  have steps : v.X.fs.length + f.fs.length ≤ n^C :=
    double (C:=C) v.steps dep (by omega) (by omega)
  have weight : (budget v.X.bs + budget f.bs)*Population.ell n ≤ W' := by
    rw [Nat.add_mul]
    exact (Nat.add_le_add v.grade wt).trans totalWeight
  have fan' : Initial.width n ≤ n^C := fan.trans (Nat.pow_le_pow_right (by omega) (by omega))
  let gX := f.widen fan'
  have step' : v.X.fs.length + gX.fs.length ≤ n^C := by
    simpa only [gX,Graded.widen,List.length_map] using steps
  let X := v.matrix.finish gX (fun j : Fin F.terms => Prepared.matrixPort L n b.roots j)
    (fun i j => F.formula.maps.left i (F.wires.get j))
    (fun i j => (congrFun (Graded.widen_run fan' f.fs (b.dataX R choice i)) _).trans
      (g.spare_left R b.paid b.path.matchJobs b.big b.root_output b.root_x i choice j))
    step' weight
  let Y := v.Y.finish V dst (fun i j => F.formula.maps.right i (F.wires.get j))
    (fun i j => g.spare_right R b.paid b.path.matchJobs b.big b.root_output b.root_y i choice j)
  let Z := v.Z.finish V dst (fun i j => F.formula.maps.out i (F.wires.get j))
    (fun i j => g.spare_out R b.paid b.path.matchJobs b.big b.root_output b.root_z i choice j)
  have work : ((Sparse.vectorCost Y.slots Y.P Y.X.length + Sparse.vectorCost Z.slots Z.P
      Z.X.length : ℕ) : ℝ) ≤ F.terms * factor (C/2) d := by
    change ((Sparse.vectorCost v.Y.slots v.Y.Q (v.Y.endSteps V).length +
      Sparse.vectorCost v.Z.slots v.Z.Q (v.Z.endSteps V).length : ℕ) : ℝ) ≤ _
    erw [(v.Y.end_size V).1,(v.Z.end_size V).1,len]
    exact v.work
  refine ⟨⟨X,Y,Z,work⟩,?_,v.Y.end_small V v.right vb,v.Z.end_small V v.output vb,?_⟩
  · refine Graded.Small.append v.first (x:=v.X) (y:=gX) ?_
    apply Graded.Small.widen
    intro u hu i z hz
    exact (hf u hu i z hz).weaken (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))))
  · change total (v.X.fs ++ gX.fs) (v.Y.endSteps V) (v.Z.endSteps V) ≤ _
    have e : exponent (v.X.fs ++ gX.fs) = exponent v.X.fs + exponent f.fs := by
      have add (s t : StepList R.1 (MatrixSlot L n d) (n^C)) :
          exponent (s ++ t) = exponent s + exponent t := by simp [exponent]
      rw [add]
      exact congrArg (exponent v.X.fs + ·) (Graded.widen_pow fan' f.fs)
    have le := double_cap v.scale pow (by omega) hn
    erw [IntegralLayers.total,e,(v.Y.end_size V).2,(v.Z.end_size V).2,ve]
    change total v.X.fs v.Y.program v.Z.program + exponent f.fs ≤ _ at le
    unfold IntegralLayers.total at le
    omega

end Loaders

theorem Loaders.readers (v : Loaders b R choice C) (hc : 220 ≤ C) :
    ∃ q : Readers R.1 n d C (space L n d) (b.formula R choice), q.Small :=
  v.readers_at hc (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega))

end Packed

/-- The remaining input concerns just the packed groups. All three
initial Fourier transforms have already been constructed. -/
def GroupEvaluation : Prop :=
  ∃ L C N : ℕ, 184801 ≤ L ∧ 2*(7*L+10267+2) ≤ C ∧
    ∀ n ≥ N, ∀ hn : 513 ≤ n, ∀ d, Φ n ≤ d → d ≤ n^5 →
    ∀ z, let a := traces hn d z
         Nonempty (Packed L a) → ∃ b : Packed L a,
          ∀ (p : choices n) (m : ℕ) (w : needed n a.lists → ℕ),
          ∀ R : Reserved n (2^maxBits n) (lengthAt n a.lists) p.val m w,
          m ≤ 2^commonBits n →
          (let f := charge (paddedAt w)
           ((transforms n a.lists).map f).sum + 2*d*(f (2^n)+f (2^(n+1))) ≤ 11620*(n*d)) →
          ∃ reader, Nonempty (Packed.Loaders b R reader C)

theorem readers_of_groups (h : GroupEvaluation) : SparseEvaluation := by
  obtain ⟨L,C,N,hL,hC,supply⟩ := h
  refine ⟨L,C,N,hL,hC,?_⟩
  intro n hn ge d hd hu z a v
  obtain ⟨b,s⟩ := supply n hn ge d hd hu z v
  refine ⟨b,?_⟩
  intro p m w R size order
  obtain ⟨reader,⟨l⟩⟩ := s p m w R size order
  exact ⟨reader,l.readers (by omega)⟩

theorem construction_of_groups (h : GroupEvaluation) : Construction :=
  construction_of_readers (readers_of_groups h)

end
end ThinMatmul.BudgetTransfer
