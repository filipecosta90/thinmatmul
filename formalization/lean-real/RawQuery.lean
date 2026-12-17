import RawAPI
import VectorSchedules
import RegResult

/-! Generate the actual list consumed by operand rendering. The
inputs and outputs are read through their port maps. Internal
operands are taken directly from the generated instructions. -/
set_option autoImplicit false
namespace ThinMatmul.RawPort
open Transpose WireNames Cascade.Compile
namespace RawCode

variable {K : Type} {I O : Type} {G : Network K I O} {m : ℕ}
    (g : RawCode G m) (l : Lists G m)

def records : List G.Reg :=
  (l.inputs.out.map g.src).map Prod.fst ++
  g.gates.flatMap operands ++ (l.outputs.out.map g.dst).map Prod.fst

theorem records_eq : g.records l = queries G := by
  simp only [records,queries,g.exact,l.inputs.ok,l.outputs.ok,List.map_map,Function.comp_def,g.src_ok,g.dst_ok]

def render {z t : ℕ} (v : Labels z t G.Reg) :=
  (g.records l).map fun i => v.form.emit i []

theorem render_eq {z t : ℕ} (v : Labels z t G.Reg) : g.render l v = write G v := by
  rw [render,g.records_eq];rfl

def price :=
  (g.cost + ((l.inputs.out.map g.src).map Prod.snd).sum +
    ((l.outputs.out.map g.dst).map Prod.snd).sum) + (l.inputs.cost + l.outputs.cost) +
    (G.inputs.size + 2*g.gates.length + G.outputs.size + 1)*8

theorem price_le : g.price l ≤
    (G.inputs.size + 2*G.gates.length + G.outputs.size + 2)*(2*m+8) := by
  have s : ((l.inputs.out.map g.src).map Prod.snd).sum ≤ G.inputs.size*m := by
    rw [l.inputs.ok,List.map_map];exact sum_bounded _ _ (fun i _ => g.src_fee i)
  have t : ((l.outputs.out.map g.dst).map Prod.snd).sum ≤ G.outputs.size*m := by
    rw [l.outputs.ok,List.map_map];exact sum_bounded _ _ (fun i _ => g.dst_fee i)
  unfold price
  rw [g.exact,Nat.mul_add _ (2*m) 8,Nat.mul_left_comm _ 2 m,two_mul (_ * m)]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) (Nat.mul_le_mul_right _ (by omega))
  · refine le_trans (Nat.add_le_add (Nat.add_le_add g.bound s) t) ?_
    rw [← Nat.add_mul,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · refine le_trans (Nat.add_le_add l.inputs.paid l.outputs.paid) ?_
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)

end RawCode
end ThinMatmul.RawPort
