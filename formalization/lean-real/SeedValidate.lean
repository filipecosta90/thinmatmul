import SeedBody
/-! Correctness, coverage and cost of exported records. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra IntegralLayers Layer WindowPower WeightedScan RealScores
open ShortListScale GroupedCopies GroupedRect.Combine StoppedList Transpose
open SmoothOrders SingleRun
open RunLoans (final)
open IntegralAlgebra.Initial (matrixRows MatrixSlot)
variable {μ : ℕ} {plain : Bool}
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d L C m p D : ℕ} {a : Three n d μ}
  {b : Packed L a plain} {w : needed n a.lists → ℕ}
  {R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w}
  {choice : PackedBranch.Group.Reader (K R.1)}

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


theorem Body.represented (u : Body b R choice C) (root : Start b R C)
    (hc : 220 ≤ C) (bnd : Initial.width n ≤ n^C)
    (cost : 2*(7*L+10267+2) ≤ C) (fit : final L a 0 ≤ final L a 1)
    (cap : Packed.space L n d ≤ actualCopies L a * (final L a 1 * final L a 2) * D)
    (pos : 1 ≤ D) (grow : (D:ℝ) ≤ Real.exp ((C:ℝ)*Φ n)) :
    (u.view root D bnd).extract.Represented n d C := by
  have totalWeight : C/2*n + C/2*n ≤ C*n := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨v,fs,eq,hY,hZ⟩ := u.certified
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
  have weight : (budget v.X.bs + budget f.bs)*Population.ell n ≤ C*n := by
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
  let q : Readers R.1 n d C (Packed.space L n d) F := ⟨X,Y,Z,work⟩
  have bits : q.Small := by
    refine ⟨?_,v.Y.end_small V v.right vb,v.Z.end_small V v.output vb,?_⟩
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

  let bands := u.bs ++ root.bs.map (shift v.X.fs.length)
  have ok : q.X.bands = bands.map RationalStop.real := by
    change v.X.bs ++ f.bs.map (shift (raw v.X.fs).length) = _
    rw [eq, (root.certified (by omega)).2]
    simp only [bands,List.map_append,List.map_map,raw,List.length_map]
    rfl
  have ev : u.view root D bnd = View.readers D q bands := by
    have rt : root.fs = f.fs := (root.certified (by omega)).1
    have hv : Ports.vector L n b.roots = dst := funext (Ports.vector_eq b R choice)
    have ue : u = Body.ofLoaders v u.bs eq := by
      cases u
      dsimp only at fs hY hZ
      subst_vars
      rfl
    rw [ue]
    unfold Body.view
    simp only [rt,Ports.inputs_eq,hv]
    have ee : inputEq (actualCopies L a) L a = v.matrix.dj := Subsingleton.elim _ _
    rw [ee]
    rfl
  rw [ev]
  exact View.packed_seed b R choice cost fit cap pos grow q bits bands ok

end ThinMatmul.BudgetTransfer.Flat
