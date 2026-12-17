import StraightArrange
import StraightBind

/-! Run a fixed number of independent products in each outer batch.
The new gate lists only use reindexing, parallel execution and sequential
composition of the six input maps. -/
namespace ThinMatmul.Straight.Tray
open Copies (major minor join_split sum_blocks)
open ScanCircuit (sumOn)
open PacketRecovery (packet_swap)
open FiniteFormula (grid grid_nd)
open ScanCost (cutoff)
variable {a b c I d e f t : Nat} {W : Type}

def project (P : Add (Grid a b) W) (d e : Nat) : Add (Grid (a*d) (b*e)) (W × Grid d e) :=
  (P.par (grid d e)).route (fun i => pair i.2 i.1) Prod.swap

theorem project_eval (P : Add (Grid a b) W) (d e : Nat) (X : Input (Grid (a*d) (b*e))) :
    (project P d e).eval X = projection P X := by
  funext w
  rw [project,Add.route_eval,Add.par_eval]
  rfl

def incoming (P : Add (Grid a b) W) (T : Tray W I t) {V : Type} (M : Add (Copy I d e) V) :=
  (project P d e).seq ((M.par (Schedule.fin t)).route
    (fun i => (T.read i.1 i.2.1,i.2.2)) id)

def outgoing (P : Add W (Grid a c)) (T : Tray W I t) {V : Type} (M : Add V (Copy I d f))
    (hd : 0<d) (hf : 0<f) :=
  (M.par (Schedule.fin t)).seq ((P.par (grid d f)).route
    (fun i => ((T.index i.2).1,(T.index i.2).2,i.1))
    (fun o : Grid (a*d) (c*f) =>
      ((minor hd o.1,minor hf o.2),(major hd o.1,major hf o.2))))

def batch (P : MM a b c) (T : Tray P.W I t) (M : Sim I d e f)
    (hd : 0<d) (hf : 0<f) : MM (a*d) (b*e) (c*f) :=
  ⟨_,(Schedule.fin t).pair M.wires,Dense.distinct_pair _ _ (List.nodup_finRange _) M.nd,
    incoming P.x T M.x,incoming P.y T M.y,outgoing P.z T M.z hd hf⟩

theorem batch_spec (P : MM a b c) (T : Tray P.W I t) (M : Sim I d e f)
    (ok : P.Correct) (h : M.SimCorrect) (hd : 0<d) (hf : 0<f) :
    let Q := batch P T M hd hf
    Q.Correct ∧ Q.products = t*M.products ∧
      Q.work = d*e*P.x.gates.length + e*f*P.y.gates.length + d*f*P.z.gates.length +
        t*M.work := by
  have test : ∀ (x : Input (Grid (a*d) (b*e))) (y : Input (Grid (b*e) (c*f)))
      (o : Grid (a*d) (c*f)),
      P.z.eval (fun w => M.calcZ
        (T.lift (projection P.x x) (T.index w).1)
        (T.lift (projection P.y y) (T.index w).1)
        ((T.index w).2,minor hd o.1,minor hf o.2))
          (major hd o.1,major hf o.2) = prodAt x y o := by
    intro x y o
    unfold Bilinear.SimCorrect at h
    simp only [h,prodAt,lift,loaded]
    rw [P.z.total P.wires P.nd]
    refine Eq.trans ?_ (sum_blocks (fun j => x (o.1,j) * y (j,o.2)))
    rw [packet_swap]
    apply Panel.total_congr
    intro j _
    have v := ok (fun i => x (pair i (minor hd o.1,j)))
      (fun i => y (pair i (j,minor hf o.2))) (major hd o.1,major hf o.2)
    simpa only [projection,Bilinear.calcZ,pair,join_split,sumOn] using v
  refine ⟨?_,by simp [batch,Bilinear.products],?_⟩
  · intro X Y o
    simp only [batch,Bilinear.calcZ,incoming,outgoing,Add.seq_eval,Add.route_eval,Add.par_eval,
      project_eval,Function.comp_apply,id]
    exact test X Y o
  · simp only [batch,Bilinear.work,Bilinear.products,incoming,outgoing,project,
      Add.seq_size,Add.route_size,Add.par_size,Schedule.size_pair,Schedule.size_fin,size_grid,
      Nat.left_distrib]
    ac_rfl

def together (P : MM a b c) [DecidableEq P.W] (M : Sim I d e f)
    (hp : 0<P.products) (hi : 0<I) (hd : 0<d) (hf : 0<f) :=
  batch P (arrange P hp hi) M hd hf

theorem together_spec (P : MM a b c) [DecidableEq P.W] (M : Sim I d e f)
    (ok : P.Correct) (h : M.SimCorrect) (hp : 0<P.products)
    (hi : 0<I) (hd : 0<d) (hf : 0<f) :
    let Q := together P M hp hi hd hf
    Q.Correct ∧ Q.products = cutoff P.products I*M.products ∧
      Q.work ≤ (d*e+e*f+d*f)*P.work + cutoff P.products I*M.work := by
  obtain ⟨v,n,w⟩ := batch_spec P (arrange P hp hi) M ok h hd hf
  refine ⟨v,n,Nat.le_trans (Nat.le_of_eq w) (Nat.add_le_add_right ?_ _)⟩
  rw [Nat.right_distrib,Nat.right_distrib]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (by unfold Bilinear.work;omega))
    (Nat.mul_le_mul_left _ (by unfold Bilinear.work;omega))) (Nat.mul_le_mul_left _ (by unfold Bilinear.work;omega))

end ThinMatmul.Straight.Tray
