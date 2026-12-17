import StraightBatch
import StraightEmit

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


def sendFirst :
    Add (Grid u v × Grid (a*x) (b*y)) (Grid u v × Tags P.W d x y e) :=
  let before := (project P.x x y).par (grid u v)
  let after := ((Emit.lower B.first).par (Schedule.fin d)).route
    (fun i => (i.2.1,T.read i.1 i.2.2.1,i.2.2.2)) id
  (before.tap after).route id (fun w => match w.2 with
    | .inl i => .inl (w.1,i)
    | .inr p => .inr (p.1,w.1,.inr p.2))

def sendRight : Add (Grid (b*y) (c*k)) (Fin d × Fin r) :=
  (project P.y y k).seq (((Emit.lower B.right).par (Schedule.fin d)).route
    (fun i => (T.read i.1 i.2.1,i.2.2)) id)

def receive : Add (Fin d × Fin r) (Grid (a*x) (c*k)) :=
  outgoing P.z T (Emit.lower B.decode) hx hk

theorem first_spec (h : Plain B.first.gates) :
    (sendFirst P T F B).gates.length = u*v*(x*y)*P.x.gates.length + d*B.first.cost ∧
      (sendFirst P T F B).eval = (stages P T F B hx hk).arrays u v := by
  obtain ⟨size,eval⟩ := Emit.lower_spec _ h
  constructor
  · simp only [sendFirst,Add.route_size,Add.tap_size,Add.par_size,Schedule.size_fin,size_grid,
      project,size,Nat.mul_assoc]
  · funext X i
    rcases i with ⟨i,w|w⟩
    · simp only [sendFirst,Add.route_eval,Add.tap_eval,Sum.elim_inl,Add.par_eval,
        project_eval]
      rfl
    · simp only [sendFirst,Add.route_eval,Add.tap_eval,Sum.elim_inr,Add.par_eval,
        project_eval,id,Function.comp_apply,eval,B.first_ok]
      rfl

theorem right_spec (h : Plain B.right.gates) :
    (sendRight P T F B).gates.length = y*k*P.y.gates.length + d*B.right.cost ∧
      (sendRight P T F B).eval = (stages P T F B hx hk).right := by
  obtain ⟨size,eval⟩ := Emit.lower_spec _ h
  constructor
  · simp only [sendRight,Add.seq_size,Add.route_size,Add.par_size,Schedule.size_fin,size_grid,
      project,size]
  · funext X i
    simp only [sendRight,Add.seq_eval,Add.route_eval,Add.par_eval,eval,Function.comp_apply,
      id,project_eval]
    rfl

theorem receive_spec (h : Plain B.decode.gates) :
    (receive P T F B hx hk).gates.length = d*B.decode.cost + x*k*P.z.gates.length ∧
      (receive P T F B hx hk).eval = (stages P T F B hx hk).out := by
  obtain ⟨size,eval⟩ := Emit.lower_spec _ h
  constructor
  · simp only [receive,outgoing,Add.seq_size,Add.route_size,Add.par_size,Schedule.size_fin,
      size_grid,size]
  · funext X i
    simp only [receive,outgoing,Add.seq_eval,Add.route_eval,Add.par_eval,eval,Function.comp_apply]
    rfl

end Tray
end ThinMatmul.Straight
