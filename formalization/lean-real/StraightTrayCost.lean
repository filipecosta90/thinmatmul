import StraightTray

namespace ThinMatmul.Straight
open MultiTensor (delta pick pair_sum mul_sum sum_mul congr_sum)
open ScanCircuit (sumOn)
open PacketRecovery (packet_swap)
open GroupedCopies (Target)
open IntegralList (ListForm)
open GroupedRect.Combine (Batch Keys blocks blocks_nd)
open FiniteFormula (grid grid_nd)
open Copies (major minor join_split sum_blocks)
open scoped Classical
variable {I x y k r e a b c u v : Nat}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (Copy I x y))
open IntegerGates (Plain)

namespace Tray
variable {d : Nat} (P : MM a b c) (T : Tray P.W I d) (F : ListForm Int (Target I x y k) r e)
  (B : Batch F u v) (hx : 0<x) (hk : 0<k)

theorem projection_cost {W : Type} (f : Add (Grid a b) W) :
    Can (x*y*f.gates.length) (projection (x:=x) (y:=y) f) := by
  have q := (f.can.par (grid x y)).route (fun i => pair i.2 i.1) Prod.swap
  rw [size_grid] at q
  exact q

theorem first_cost (h : Plain B.first.gates) :
    Can (u*v*(x*y)*P.x.gates.length + d*B.first.cost)
      ((stages P T F B hx hk).arrays u v) := by
  have prior := (projection_cost (x:=x) (y:=y) P.x).par (grid u v)
  rw [size_grid,← Nat.mul_assoc] at prior
  have post := ((network B.first h).par (Schedule.fin d)).route
    (fun i => (i.2.1,T.read i.1 i.2.2.1,i.2.2.2)) id
  rw [Schedule.size_fin] at post
  intro A r X z g
  refine (prior A r X z g).seq ?_
  intro s rs f
  refine (post A s _ (rs z) f).post ?_
  intro t st q i
  rcases i with ⟨i,w|w⟩
  · exact st (f (i,w))
  have q' := q (w.1,i,.inr w.2)
  simp only [Function.comp_apply,id,B.first_ok] at q'
  exact q'

theorem right_cost (h : Plain B.right.gates) :
    Can (y*k*P.y.gates.length + d*B.right.cost) (stages P T F B hx hk).right := by
  have post := ((network B.right h).par (Schedule.fin d)).route
    (fun i => (T.read i.1 i.2.1,i.2.2)) id
  rw [Schedule.size_fin] at post
  exact (projection_cost (x:=y) (y:=k) P.y).seq post

theorem out_cost (h : Plain B.decode.gates) :
    Can (d*B.decode.cost + x*k*P.z.gates.length) (stages P T F B hx hk).out := by
  have prior := (network B.decode h).par (Schedule.fin d)
  have post := (P.z.can.par (grid x k)).route
    (fun i => ((T.index i.2).1,(T.index i.2).2,i.1))
    (fun o : Grid (a*x) (c*k) =>
      ((minor hx o.1,minor hk o.2),(major hx o.1,major hk o.2)))
  rw [Schedule.size_fin] at prior
  rw [size_grid] at post
  exact prior.seq post

include T hx hk in
theorem expanded (ok : P.Correct) (good : F.multiple id 1)
    (first : Plain B.first.gates) (right : Plain B.right.gates) (out : Plain B.decode.gates)
    (hu : 0<u) {t : Nat} (ht : 0<t) (C : MM u v t) (test : C.Correct) :
    ∃ Q : MM (a*x*u) (b*y*v) (c*k), Q.Correct ∧ ∃ groups,
      groups*t ≤ (P.products*(x*y)+d*e)*t+d*r ∧ Q.products = groups*C.products ∧
      Q.work ≤ groups*C.work +
        (u*v*(x*y)*P.x.gates.length + v*(y*k)*P.y.gates.length + u*(x*k)*P.z.gates.length) +
        d*(B.first.cost + v*B.right.cost + u*B.decode.cost) := by
  let f := stages P T F B hx hk
  obtain ⟨Q,hq,g,w⟩ := f.run (valid P T F B hx hk ok good) (first_cost P T F B hx hk first)
    (right_cost P T F B hx hk right) (out_cost P T F B hx hk out) hu ht C test
  refine ⟨Q,hq,(f.tasks t).length,?_,g,Nat.le_trans w ?_⟩
  · refine Nat.le_trans (PowerFormula.Group.grouping f.key f.wires.entries f.pool.entries
      f.no_keys t) ?_
    change f.pool.size * t + f.wires.size ≤ _
    simp [f,stages,Bilinear.products]
  · simp only [Nat.left_distrib]
    exact Nat.le_of_eq (by ac_rfl)

end Tray
end ThinMatmul.Straight
