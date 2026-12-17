import ThinMatmul.PackedRamCircuit

/-!
# Scalar circuit simulation in a direct power of a ring

The same instruction list updates the same registers, with repeated
constants, lane-wise additions and subtractions, and one pair-table
evaluation for each multiplication. The ring need not be commutative.
-/
namespace ThinMatmul.PackedRam
open Lean.Grind Universal
universe u
variable {K : Type u} {I O : Type} {g w s M m P : Nat}

inductive Gate (K : Type u) (I : Type) where
  | const (c : K)
  | input (i : I)
  | add (i j : Nat)
  | sub (i j : Nat)
  | mul (i j : Nat)

abbrev Program (K : Type u) (I : Type) := List (Nat × Gate K I)

variable [Ring K]

def times (K : Type u) [Ring K] : Biadditive K K K :=
  ⟨(· * ·),Semiring.right_distrib,Semiring.left_distrib⟩

def scalar (x : I → K) (a : Nat → K) : Gate K I → K
  | .const c => c
  | .input i => x i
  | .add i j => a i + a j
  | .sub i j => a i - a j
  | .mul i j => a i * a j

def execute (x : I → K) : Program K I → (Nat → K) → (Nat → K)
  | [], a => a
  | (j,f) :: l, a => execute x l (fun r => if r = j then scalar x a f else a r)

variable (E : Encoding K s)

def tupleGate (w : Nat) (x : I → Fin g → K) (a : Nat → Fin g → K) : Gate K I → Fin g → K
  | .const c => fun _ => c
  | .input i => x i
  | .add i j => fun k => a i k + a j k
  | .sub i j => fun k => a i k - a j k
  | .mul i j => product (times K) E E w (a i) (a j)

theorem gate_correct (hw : 0 < w) (x : I → Fin g → K) (a : Nat → Fin g → K)
    (f : Gate K I) (k : Fin g) :
    tupleGate E w x a f k = scalar (fun i => x i k) (fun r => a r k) f := by
  cases f <;> first | rfl | exact product_correct (times K) E E hw _ _ k

def simulate (w : Nat) (x : I → Fin g → K) :
    Program K I → (Nat → Fin g → K) → (Nat → Fin g → K)
  | [], a => a
  | (j,f) :: l, a => simulate w x l (fun r => if r = j then tupleGate E w x a f else a r)

theorem simulate_correct (hw : 0 < w) (x : I → Fin g → K) (l : Program K I)
    (a : Nat → Fin g → K) (r : Nat) (k : Fin g) :
    simulate E w x l a r k = execute (fun i => x i k) l (fun j => a j k) r := by
  induction l generalizing a with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨j,f⟩ := p
    rw [simulate,execute,ih]
    congr 2
    funext z
    split <;> first | rfl | exact gate_correct E hw _ _ _ _

def scalarOutput (l : Program K (Cell M m ⊕ Cell m P)) (out : Cell M P → Nat)
    (X : Cell M m → K) (Y : Cell m P → K) (o : Cell M P) :=
  execute (Sum.elim X Y) l (fun _ => 0) (out o)

def tupleOutput (w : Nat) (l : Program K (Cell M m ⊕ Cell m P)) (out : Cell M P → Nat)
    (X : Cell M m → Fin g → K) (Y : Cell m P → Fin g → K) (o : Cell M P) :=
  simulate E w (Sum.elim X Y) l (fun _ _ => 0) (out o)

theorem packed_scalar (hg : 0 < g) (hw : 0 < w)
    (l : Program K (Cell M m ⊕ Cell m (blocks P g))) (out : Cell M (blocks P g) → Nat)
    (ok : ∀ A B o, scalarOutput l out A B o = matrix (times K) A B o)
    (X : Cell M m → K) (Y : Cell m P → K) :
    writeRows P (tupleOutput E w l out (left g X) (adjacent g Y)) =
      rowOrder (matrix (times K) X Y) := by
  apply columns (times K) hg X Y
  intro a b o k
  rw [tupleOutput,simulate_correct E hw]
  have h : (fun i => Sum.elim a b i k) = Sum.elim (fun i => a i k) (fun j => b j k) :=
    funext fun i => by cases i <;> rfl
  rw [h]
  exact ok _ _ _

end ThinMatmul.PackedRam
