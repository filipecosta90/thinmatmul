import StraightTiling

namespace ThinMatmul.Straight
open Copies (major minor join_split sum_blocks)
open ScanCircuit (sumOn)
open PacketRecovery (packet_swap)
open FiniteFormula (grid)
open ScanCost (cutoff)
variable {a b c I d e f t : Nat}

abbrev Sim (I d e f : Nat) := Bilinear (Copy I d e) (Copy I e f) (Copy I d f)

def Bilinear.SimCorrect (M : Sim I d e f) :=
  ∀ X Y (o : Copy I d f), M.calcZ X Y o =
    prodAt (fun i => X (o.1,i)) (fun j => Y (o.1,j)) o.2

namespace Tray

theorem copies (P : MM a b c) (T : Tray P.W I t) (M : Sim I d e f)
    (ok : P.Correct) (h : M.SimCorrect) (hd : 0<d) (hf : 0<f) :
    ∃ Q : MM (a*d) (b*e) (c*f), Q.Correct ∧ Q.products = t*M.products ∧
      Q.work ≤ d*e*P.x.gates.length + e*f*P.y.gates.length + d*f*P.z.gates.length +
        t*M.work := by
  let s := Schedule.fin t
  let l := ((M.x.can.par s).route (fun i => (T.read i.1 i.2.1,i.2.2)) id)
  let m := ((M.y.can.par s).route (fun i => (T.read i.1 i.2.1,i.2.2)) id)
  let n := (P.z.can.par (grid d f)).route
    (fun i => ((T.index i.2).1,(T.index i.2).2,i.1))
    (fun o : Grid (a*d) (c*f) =>
      ((minor hd o.1,minor hf o.2),(major hd o.1,major hf o.2)))
  have X := (projection_cost (x:=d) (y:=e) P.x).seq l
  have Y := (projection_cost (x:=e) (y:=f) P.y).seq m
  have Z := (M.z.can.par s).seq n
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
  obtain ⟨Q,v,pr,w⟩ := package (s.pair M.wires)
    (Dense.distinct_pair _ _ (List.nodup_finRange _) M.nd) _ _ _ X Y Z test
  refine ⟨Q,v,pr.trans (by simp [s,Bilinear.products]),Nat.le_trans w ?_⟩
  simp only [s,Schedule.size_pair,Schedule.size_fin,size_grid,Bilinear.work,Bilinear.products,
    Nat.left_distrib]
  exact Nat.le_of_eq (by ac_rfl)

end Tray

theorem Bilinear.independent {P : MM a b c} {M : Sim I d e f}
    (ok : P.Correct) (h : M.SimCorrect) (hp : 0<P.products)
    (hi : 0<I) (hd : 0<d) (hf : 0<f) :
    ∃ Q : MM (a*d) (b*e) (c*f), Q.Correct ∧
      Q.products = cutoff P.products I*M.products ∧
      Q.work ≤ (d*e + e*f + d*f)*P.work + cutoff P.products I*M.work := by
  obtain ⟨Q,v,e₁,w⟩ := Tray.copies P (place P hp hi) M ok h hd hf
  refine ⟨Q,v,e₁,Nat.le_trans w (Nat.add_le_add_right ?_ _)⟩
  rw [Nat.right_distrib,Nat.right_distrib]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (by unfold work;omega))
    (Nat.mul_le_mul_left _ (by unfold work;omega))) (Nat.mul_le_mul_left _ (by unfold work;omega))

end ThinMatmul.Straight
