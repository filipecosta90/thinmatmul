import ReadersCompletePower

/-! The final Fourier program costs at most n^31 additional powers
of the common modulus. Its two vector transforms cost none. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000
set_option exponentiation.threshold 1200
namespace ThinMatmul.BudgetTransfer.Packed
open IntegralAlgebra IntegralLayers Layer WindowPower
open SmoothOrders SingleRun
open Initial (MatrixSlot)
noncomputable section
variable {μ n d L C p m : ℕ} {plain : Bool} {a : Three n d μ}
  {b : Packed L a plain} {w : needed n a.lists → ℕ}
  {R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w}
  {choice : PackedBranch.Group.Reader (K R.1)}

theorem Loaders.readers_power (v : Loaders b R choice C) (hc : 220 ≤ C)
    (power : total v.X.fs v.Y.program v.Z.program ≤ 3*n^1003) :
    ∃ q : Readers R.1 n d C (space L n d) (b.formula R choice),
      total q.X.X q.Y.X q.Z.X ≤ n^1004 := by
  let g := b.path.built
  let F := b.formula R choice
  let V := Prepared.vectors R L b.roots
  let f := Initial.finalSteps R L C (by omega) g.hn g.hu
  let dst := g.vectorPort R b.paid b.path.matchJobs b.big choice
  have hn := g.hn
  obtain ⟨fan,dep,wt,_,_⟩ := Initial.final_cost (L:=L) a hn g.hm g.hd g.hu
    (show 110 ≤ C/2 by omega) R
  have vc := g.spare_vector_cost R b.paid b.path.matchJobs b.big choice
  have len : V.length = 2*d := vc.2.1
  have ve : exponent V = 0 := vc.2.2.1
  have steps : v.X.fs.length + f.fs.length ≤ n^C :=
    by
      have h := Nat.pow_le_pow_right (by omega : 0 < n) (show C/2+1 ≤ C by omega)
      rw [pow_succ] at h
      have t := Nat.mul_le_mul_left (n^(C/2)) (show 2 ≤ n by omega)
      have d := v.steps
      have dep' : f.fs.length ≤ n^(C/2) := dep
      omega
  have weight : (budget v.X.bs + budget f.bs)*Population.ell n ≤ C*n := by
    rw [Nat.add_mul]
    exact (Nat.add_le_add v.grade wt).trans (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega))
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
  refine ⟨⟨X,Y,Z,work⟩,?_⟩
  change total (v.X.fs ++ gX.fs) (v.Y.endSteps V) (v.Z.endSteps V) ≤ _
  have e : exponent (v.X.fs ++ gX.fs) = exponent v.X.fs + exponent f.fs := by
    have add (s t : StepList R.1 (MatrixSlot L n d) (n^C)) :
        exponent (s ++ t) = exponent s + exponent t := by simp [exponent]
    rw [add]
    exact congrArg (exponent v.X.fs + ·) (Graded.widen_pow fan' f.fs)
  have root : exponent f.fs ≤ n^31 := by
    have le := (Initial.measures R hn g.hd g.hu).2.1.trans_le
      (Initial.dimensions R hn g.hd g.hu).2.2
    exact (Parallel.power _ _).trans_le le
  erw [IntegralLayers.total,e,(v.Y.end_size V).2,(v.Z.end_size V).2,ve]
  have up := Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 31 ≤ 1003)
  have more := Nat.mul_le_mul_left (n^1003) (show 4 ≤ n by omega)
  unfold IntegralLayers.total at power
  rw [pow_succ n 1003]
  omega

end
end ThinMatmul.BudgetTransfer.Packed

