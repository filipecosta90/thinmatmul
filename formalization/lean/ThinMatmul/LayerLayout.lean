import ThinMatmul.LayerSequence

/-!
# Placing a padded tensor in a flat buffer

Use the first occurrence of each tuple in the product enumeration.
This also works for schedules with repeated coordinates.
-/
namespace ThinMatmul.Layer
open Lean.Grind ThinMatmul.SpareCopies
universe u
variable {K : Type u} [CommRing K] {I : Type} {P N : Nat}

namespace Layout
variable [DecidableEq I] (s : Schedule I) (room : s.size ≤ N)

def addr (i : I) : Fin N :=
  ⟨s.entries.idxOf i, Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (s.covers i)) room⟩

def find (j : Fin N) : Option I :=
  s.entries[j.val]?.bind fun i => if addr s room i = j then some i else none

def ofSchedule : Layout I (Fin N) where
  put := addr s room
  get := find s room
  read i := by
    have h := List.idxOf_lt_length_of_mem (s.covers i)
    simp [find,addr,List.getElem?_eq_getElem h]
  inv j i h := by
    unfold find at h
    cases e : s.entries[j.val]? with
    | none => simp [e] at h
    | some a =>
      simp only [e,Option.bind_some] at h
      split at h
      · obtain rfl := Option.some.inj h
        assumption
      · contradiction

def cellSchedule (h : Nat) : (l : List (Factor K)) → Schedule (cells (h+1) l)
  | [] => ⟨[()],fun _ => List.mem_cons_self⟩
  | a::l => ((Schedule.fin (h+1)).pair a.rows).pair (cellSchedule h l)

theorem cell_size (h : Nat) (l : List (Factor K)) : (cellSchedule h l).size = space h l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [cells,cellSchedule,Schedule.size_pair,Schedule.size_fin,space,ih]

def cellEq (h : Nat) :
    (l : List (Factor K)) → Support l P → DecidableEq (cells (h+1) l)
  | [], _ => inferInstanceAs (DecidableEq Unit)
  | a::l, support =>
    letI := support.eq a List.mem_cons_self
    letI := cellEq h l support.tail
    inferInstanceAs (DecidableEq ((Fin (h+1) × a.idx) × cells (h+1) l))

def tensor (h : Nat) (l : List (Factor K)) (support : Support l P)
    (capacity : space h l ≤ N) : Layout (cells (h+1) l) (Fin N) :=
  letI := cellEq h l support
  ofSchedule (cellSchedule h l) (by rw [cell_size]; exact capacity)

end Layout

def Job.flat (h : Nat) (l : List (Factor K)) (support : Support l P)
    (capacity : space h l ≤ N)
    (load : Wire K (Fin N) (cells h l)) (save : Wire K (cells h l) (Fin N)) :
    Job K (Fin N) P :=
  ⟨h,l,support,Layout.tensor h l support capacity,load,save⟩

end ThinMatmul.Layer
