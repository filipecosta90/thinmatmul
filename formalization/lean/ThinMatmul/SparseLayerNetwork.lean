import ThinMatmul.DenseNetwork
import ThinMatmul.LayerRows

/-!
# Compiling sparse layers for the shared scans

Two register banks alternate between input and output. Clearing
one output and accumulating its row never alters the current input
bank. A single scratch register suffices, even with repeated edges.
-/
namespace ThinMatmul.Layer.Sparse
open Lean.Grind Transpose Dense
open GradedExpansion.Plan (sumOn sumOn_cons)
universe u
variable {K : Type u} {S : Type} {P : Nat}

def bank (b : Bool) (i : S) : Reg S S := if b then dst i else src i

def terms (b : Bool) (j : S) (edges : List (S × K)) : List (Gate K (Reg S S)) :=
  edges.flatMap fun a =>
    [.clear tmp,.add tmp (bank b a.1),.scale a.2 tmp,.add (bank (!b) j) tmp]

def write (b : Bool) (f : Step K S P) (j : S) :=
  Gate.clear (bank (!b) j) :: terms b j ((f j).main :: (f j).extra)

def layer (b : Bool) (f : Step K S P) (rows : List S) := rows.flatMap (write b f)

def code (s : Schedule S) : Bool → List (Step K S P) → List (Gate K (Reg S S))
  | _, [] => []
  | b, f::fs => layer b f s.entries ++ code s (!b) fs

def lastBank : Bool → Nat → Bool
  | b,0 => b
  | b,n+1 => lastBank (!b) n

theorem term_cost (b : Bool) (j : S) (edges : List (S × K)) :
    ((terms b j edges).map Gate.cost).sum = 3*edges.length := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    unfold terms at *
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.length_cons]
    simp [Gate.cost]; omega

theorem layer_cost (b : Bool) (f : Step K S P) (rows : List S) :
    ((layer b f rows).map Gate.cost).sum ≤ rows.length * (3*(P+1)) := by
  induction rows with
  | nil => simp [layer]
  | cons j rows ih =>
    unfold layer at *
    rw [List.flatMap_cons,List.map_append,List.sum_append,write,List.map_cons,List.sum_cons,
      term_cost,List.length_cons,List.length_cons,Nat.succ_mul rows.length]
    have := (f j).fit
    simp only [Gate.cost]; omega

theorem code_cost (s : Schedule S) (b : Bool) (fs : List (Step K S P)) :
    ((code s b fs).map Gate.cost).sum ≤ s.size * (3*(P+1)*fs.length) := by
  induction fs generalizing b with
  | nil => simp [code]
  | cons f fs ih =>
    rw [code,List.map_append,List.sum_append,List.length_cons,Nat.mul_succ,Nat.mul_add,
      Nat.add_comm _ (s.size * (3*(P+1)))]
    exact Nat.add_le_add (layer_cost b f _) (ih _)

variable [DecidableEq S]

def network (s : Schedule S) (nd : s.entries.Nodup) (fs : List (Step K S P)) :
    Network K S S where
  Reg := Reg S S
  eqReg := inferInstance
  regs := Dense.regs s s
  distinct := Dense.distinct _ _ nd nd
  inputs := s
  outputs := s
  inDistinct := nd
  outDistinct := nd
  input := src
  output := bank (lastBank false fs.length)
  gates := code s false fs

def work (P j : Nat) := 1 + 3*(P+1)*j

theorem cost (s : Schedule S) (nd : s.entries.Nodup) (fs : List (Step K S P)) :
    (network s nd fs).cost ≤ s.size * work P fs.length := by
  rw [work,Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add_left (code_cost s false fs) _

variable [CommRing K] (b : Bool)

theorem unchanged (j : S) (edges : List (S × K)) (v : Reg S S → K) (i : S) :
    execute v (terms b j edges) (bank b i) = v (bank b i) := by
  induction edges generalizing v with
  | nil => rfl
  | cons a es ih =>
    unfold terms execute at *
    rw [List.flatMap_cons,List.foldl_append,ih]
    cases b <;> simp [Gate.run,put,bank,src,dst,tmp]

theorem accumulated (j : S) (edges : List (S × K)) (v : Reg S S → K) (i : S) :
    execute v (terms b j edges) (bank (!b) i) = v (bank (!b) i) +
      if i = j then sumOn edges (Row.read (fun k => v (bank b k))) else 0 := by
  induction edges generalizing v with
  | nil => simp [terms,execute,GradedExpansion.Plan.sumOn,AddCommMonoid.add_zero]
  | cons a es ih =>
    unfold terms execute at *
    rw [List.flatMap_cons,List.foldl_append,ih,sumOn_cons]
    by_cases eq : i = j <;> cases b <;>
      simp [Gate.run,put,bank,src,dst,tmp,eq,Row.read] <;> grind

theorem write_input (f : Step K S P) (j : S) (v : Reg S S → K) :
    (fun i => execute v (write b f j) (bank b i)) = fun i => v (bank b i) := by
  funext i
  rw [write,show ∀ (g : Gate K (Reg S S)) gs, execute v (g::gs) = execute (g.run v) gs
    from fun _ _ => rfl,unchanged]
  cases b <;> simp [Gate.run,put,bank,src,dst]

theorem write_output (f : Step K S P) (j : S) (v : Reg S S → K) (i : S) :
    execute v (write b f j) (bank (!b) i) =
      if i = j then (f i).eval (fun k => v (bank b k)) else v (bank (!b) i) := by
  rw [write,show ∀ (g : Gate K (Reg S S)) gs, execute v (g::gs) = execute (g.run v) gs
    from fun _ _ => rfl,accumulated,sumOn_cons]
  by_cases eq : i = j <;> cases b <;>
    simp [Gate.run,put,bank,src,dst,eq,Row.eval,AddCommMonoid.zero_add,AddCommMonoid.add_zero]

end ThinMatmul.Layer.Sparse
