import ThinMatmul.TwoColumns

/-!
An executable interpretation of the product layer. Compute each scheduled
product once. All output forms look up its stored value by wire name. List
traversals here model wiring and do not perform scalar arithmetic.
-/

namespace ThinMatmul
open Lean.Grind
universe u

namespace Schedule
variable {ι : Type} {K : Type u} [CommRing K]

def lookup [DecidableEq ι] (i : ι) : List (ι × K) → K
  | [] => 0
  | (j,v) :: rest => if i = j then v else lookup i rest

theorem lookup_map [DecidableEq ι] (s : Schedule ι) (f : ι → K) (i : ι) :
    lookup i (s.entries.map (fun j => (j, f j))) = f i := by
  suffices h : ∀ l : List ι, i ∈ l →
      lookup i (l.map (fun j => (j,f j))) = f i from h s.entries (s.covers i)
  intro l hi
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    simp only [List.map_cons, lookup]
    split
    · subst a; rfl
    · apply ih; simp_all

end Schedule

namespace Circuit
variable {L R O : Type} {K : Type u} [CommRing K] (C : Circuit L R O)

def table (x : L → K) (y : R → K) : List (C.Wire × K) :=
  C.gates.entries.map (fun g => (g, (C.left g).eval x * (C.right g).eval y))

theorem table_length (x : L → K) (y : R → K) : (C.table x y).length = C.products := by
  simp [table, products, Schedule.size]

def run [DecidableEq C.Wire] (x : L → K) (y : R → K) : List (O × K) :=
  let t := C.table x y
  C.outputs.entries.map (fun o => (o, (C.decode o).eval (fun i => Schedule.lookup i t)))

theorem run_eq [DecidableEq C.Wire] (x : L → K) (y : R → K) :
    C.run x y = C.outputs.entries.map (fun o => (o, C.eval x y o)) := by
  unfold run table eval
  have h := C.gates.lookup_map (fun g => (C.left g).eval x * (C.right g).eval y)
  simp only [h]

theorem run_lookup [DecidableEq O] [DecidableEq C.Wire] (x : L → K) (y : R → K) (o : O) :
    Schedule.lookup o (C.run x y) = C.eval x y o := by
  rw [C.run_eq]
  exact C.outputs.lookup_map _ o

end Circuit

namespace TwoColumns

instance (n : Nat) : DecidableEq (circuit n).Wire := inferInstanceAs (DecidableEq (Wire n))

theorem run_correct {K : Type u} [CommRing K] {n : Nat}
    (M : Square n → K) (V : Columns n → K) (o : Columns n) :
    Schedule.lookup o ((circuit n).run M V) = matmulTwo M V o := by
  rw [Circuit.run_lookup, correct]

end TwoColumns

end ThinMatmul
