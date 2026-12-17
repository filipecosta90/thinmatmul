import RegSketch

/-! Traverse names with an accumulator so a passive index incurs
one traversal. Include each scheduled port and both operands of an
arithmetic instruction in the resulting stream. -/
set_option autoImplicit false
namespace ThinMatmul.WireNames
open Transpose
universe w
variable {K : Type w} {I O R : Type} {B d : ℕ}

namespace Shape
def emit : {A : Type} → Shape A → A → List ℕ → List ℕ
  | _,.unit,_,w => w
  | _,.bool,x,w => x.toNat :: w
  | _,.ord _,x,w => x.val :: w
  | _,.plus a _,.inl x,w => 0 :: a.emit x w
  | _,.plus _ b,.inr x,w => 1 :: b.emit x w
  | _,.pair a b,(x,y),w => a.emit x (b.emit y w)

def nodes : {A : Type} → Shape A → A → ℕ
  | _,.unit,_ | _,.bool,_ | _,.ord _,_ => 1
  | _,.plus a _,.inl x => a.nodes x + 1
  | _,.plus _ b,.inr x => b.nodes x + 1
  | _,.pair a b,(x,y) => a.nodes x + b.nodes y + 1

theorem emit_eq (s : Shape R) (r : R) (w : List ℕ) :
    s.emit r w = s.name r ++ w ∧ s.nodes r ≤ 2*s.depth+1 := by
  induction s generalizing w with
  | plus a b u v =>
    cases r with
    | inl x =>
      exact ⟨congrArg (List.cons _) (u x w).1, by
        simp only [nodes,depth];have := (u x w).2; omega⟩
    | inr y =>
      exact ⟨congrArg (List.cons _) (v y w).1, by
        simp only [nodes,depth];have := (v y w).2; omega⟩
  | pair a b u v =>
    obtain ⟨x,y⟩ := r
    rw [emit,(u _ _).1,(v _ _).1,name,List.append_assoc,nodes,depth]
    exact ⟨rfl,by have := (u x w).2; have := (v y w).2; omega⟩
  | _ => exact ⟨rfl,by simp [nodes,depth]⟩

def same (s : Shape R) (i j : R) := decide (s.emit i [] = s.emit j [])

theorem same_iff (s : Shape R) (i j : R) : s.same i j = true ↔ i = j := by
  rw [same,decide_eq_true_eq,(s.emit_eq _ _).1,(s.emit_eq _ _).1,List.append_nil,List.append_nil]
  exact s.inj.eq_iff

end Shape

def operands : Gate K R → List R
  | .scale _ i | .clear i => [i]
  | .add i j | .sub i j => [i,j]

def queries (G : Network K I O) :=
  G.inputs.entries.map G.input ++ G.gates.flatMap operands ++ G.outputs.entries.map G.output

def write (G : Network K I O) (l : Labels B d G.Reg) :=
  (queries G).map fun i => l.form.emit i []

def charge (G : Network K I O) (l : Labels B d G.Reg) :=
  ((queries G).map fun i => l.form.nodes i * (B+1)).sum

theorem queries_le (G : Network K I O) :
    (queries G).length ≤ G.inputs.size + 2*G.gates.length + G.outputs.size := by
  simp only [queries,List.length_append,List.length_map,List.length_flatMap,Schedule.size]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  rw [mul_comm]
  exact Cascade.Compile.sum_bounded _ _ (fun i _ => by cases i <;> simp [operands])

theorem write_labels (G : Network K I O) (l : Labels B d G.Reg) :
    ∀ x ∈ write G l, x.length ≤ d ∧ ∀ i ∈ x, i < B := by
  intro x hx
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  rw [(l.form.emit_eq _ _).1,List.append_nil]
  exact ⟨(l.form.short r).1.trans l.short,fun i h => ((l.form.short r).2 i h).trans_le l.small⟩

theorem charge_le (G : Network K I O) (l : Labels B d G.Reg) :
    charge G l ≤ (G.inputs.size + 2*G.gates.length + G.outputs.size) * ((2*d+1)*(B+1)) := by
  refine le_trans (Cascade.Compile.sum_bounded _ _ ?_) (Nat.mul_le_mul_right _ (queries_le G))
  exact fun i _ => Nat.mul_le_mul_right _ ((l.form.emit_eq i []).2.trans
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ l.short)))

end ThinMatmul.WireNames
