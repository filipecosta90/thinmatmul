import ThinMatmul.PackedRamColumns

/-!
# Packed evaluation of a biadditive circuit

A single execution of the product layer computes all lanes. The
hypothesis for the whole matrix is just integer basis correctness
of the smaller circuit with one output per group.
-/
namespace ThinMatmul.PackedRam
open Lean.Grind Universal
universe u v z
variable {U : Type u} {V : Type v} {W : Type z}
  [IntModule U] [IntModule V] [IntModule W]
variable {I J O : Type} {g w s t M m P : Nat}

def forms (x : I → Fin g → U) : Form I → Fin g → U
  | .zero => fun _ => 0
  | .read j => x j
  | .add f h => fun k => forms x f k + forms x h k
  | .sub f h => fun k => forms x f k - forms x h k

theorem forms_correct (x : I → Fin g → U) (f : Form I) (k : Fin g) :
    forms x f k = linear (fun i => x i k) f := by
  induction f <;> simp only [forms,linear, *]

variable (μ : Biadditive U V W) (E : Encoding U s) (F : Encoding V t)

def gateTable (w : Nat) (C : Circuit I J O) (x : I → Fin g → U) (y : J → Fin g → V) :=
  C.gates.entries.map (fun a =>
    (a,product μ E F w (forms x (C.left a)) (forms y (C.right a))))

theorem gate_count (w : Nat) (C : Circuit I J O) (x : I → Fin g → U) (y : J → Fin g → V) :
    (gateTable μ E F w C x y).length = C.products := by
  rw [gateTable,List.length_map]; rfl

def evaluate (w : Nat) (C : Circuit I J O) [DecidableEq C.Wire]
    (x : I → Fin g → U) (y : J → Fin g → V) :=
  let l := gateTable μ E F w C x y
  fun o => forms (fun a => lookup a l) (C.decode o)

theorem evaluate_correct (hw : 0 < w) (C : Circuit I J O) [DecidableEq C.Wire]
    (x : I → Fin g → U) (y : J → Fin g → V) (o : O) (k : Fin g) :
    evaluate μ E F w C x y o k =
      Universal.eval μ C (fun i => x i k) (fun j => y j k) o := by
  let z := fun a => product μ E F w (forms x (C.left a)) (forms y (C.right a))
  have h (a : C.Wire) : lookup a (gateTable μ E F w C x y) = z a := by
    suffices h : ∀ l : List C.Wire, a ∈ l →
        lookup a (l.map (fun b => (b,z b))) = z a from h _ (C.gates.covers a)
    intro l ha
    induction l with
    | nil => contradiction
    | cons b l ih =>
      rw [List.map_cons,lookup]
      split
      · subst b; rfl
      · apply ih; simp_all
  simp only [evaluate,forms_correct,h,z,product_correct μ E F hw,Universal.eval]

def pairs (m : Nat) (o : Cell M P) : List (Cell M m × Cell m P) :=
  (List.finRange m).map fun k => ((o.1,k),(k,o.2))

theorem packed_universal (hg : 0 < g) (hw : 0 < w)
    (C : Circuit (Cell M m) (Cell m (blocks P g)) (Cell M (blocks P g)))
    [DecidableEq C.Wire]
    (basis : ∀ o i j, C.eval (Universal.unit i) (Universal.unit j) o =
      intTarget (pairs m o) (Universal.unit i) (Universal.unit j))
    (X : Cell M m → U) (Y : Cell m P → V) :
    writeRows P (evaluate μ E F w C (left g X) (adjacent g Y)) = rowOrder (matrix μ X Y) := by
  apply columns μ hg X Y
  intro a b o k
  rw [evaluate_correct μ E F hw]
  have z := transfer μ ((Schedule.fin M).pair (Schedule.fin m))
    ((Schedule.fin m).pair (Schedule.fin (blocks P g))) C o _ (basis o)
    (fun i => a i k) (fun j => b j k)
  simpa only [target,pairs,matrix,List.map_map,Function.comp_def] using z

end ThinMatmul.PackedRam
