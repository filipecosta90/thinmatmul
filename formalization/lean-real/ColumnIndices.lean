import ColumnXChain

/-! Finite coordinate equality and the two directions of concatenation. -/
set_option autoImplicit false
namespace ThinMatmul.IntegralAlgebra.Initial.Replay
open SpareCopies Layer PackedFourier.X
universe u
variable {F : Type u} [Lean.Grind.CommRing F]

inductive Decisions : List (SpareCopies.Factor F) → Type (max 1 u)
  | nil : Decisions []
  | cons {a : SpareCopies.Factor F} {l : List (SpareCopies.Factor F)} :
      DecidableEq a.idx → Decisions l → Decisions (a::l)

namespace Decisions

def append {l r : List (SpareCopies.Factor F)} (u : Decisions l) (v : Decisions r) :
    Decisions (l++r) := by
  match u with
  | .nil => exact v
  | .cons e t => exact .cons e (append t v)

def base (ds : List (Fourier.Digit F)) : Decisions (Fourier.factors ds) := by
  match ds with
  | [] => exact .nil
  | i::l => exact .cons (inferInstanceAs (DecidableEq (Fin i.n))) (base l)

def copies (ds : List (Fourier.Digit F)) (t : ℕ) : Decisions (bundle ds t) := by
  match t with
  | 0 => rw [bundle]; exact .nil
  | j+1 => rw [bundle];exact (base ds).append (copies ds j)

def cellsEq {l : List (SpareCopies.Factor F)} (a : Decisions l) (h : ℕ) :
    DecidableEq (cells h l) := by
  match a with
  | .nil => exact inferInstanceAs (DecidableEq Unit)
  | @cons _ _ b l e rest =>
    letI := e
    letI := cellsEq rest h
    exact inferInstanceAs (DecidableEq ((Fin h × b.idx) × cells h l))

def coordEq {l : List (SpareCopies.Factor F)} (a : Decisions l) :
    DecidableEq (coords l) := by
  match a with
  | .nil => exact inferInstanceAs (DecidableEq Unit)
  | @cons _ _ b l e rest =>
    letI := e
    letI := coordEq rest
    exact inferInstanceAs (DecidableEq (b.idx × coords l))

end Decisions

def addressEq (h t : ℕ) : DecidableEq (addresses h t) := by
  match t with
  | 0 => exact inferInstanceAs (DecidableEq Unit)
  | i+1 =>
    letI := addressEq h i
    exact inferInstanceAs (DecidableEq (Fin h × addresses h i))

def merge (l r : List (SpareCopies.Factor F)) : coords l → coords r → coords (l++r) :=
  match l with
  | [] => fun _ y => y
  | _::l => fun x y => (x.1,merge l r x.2 y)

theorem merge_eq (l r : List (SpareCopies.Factor F)) : merge l r = join l r := by
  induction l with
  | nil => rfl
  | cons a l ih => funext x y;rw [merge,ih];rfl

def separate (l r : List (SpareCopies.Factor F)) : coords (l++r) → coords l × coords r :=
  match l with
  | [] => fun y => ((),y)
  | _::l => fun z => ((z.1,(separate l r z.2).1),(separate l r z.2).2)

theorem separate_merge (l r : List (SpareCopies.Factor F)) (x : coords l) (y : coords r) :
    separate l r (merge l r x y) = (x,y) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [merge,separate,ih]; rfl

end ThinMatmul.IntegralAlgebra.Initial.Replay
