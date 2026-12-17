import ThinMatmul.WindowCursor

/-!
Operations on two distinct occurrences of roots commute, even when
their types or their reader data happen to coincide.
-/
namespace ThinMatmul.BlockVariance.Reader.Cursor
open Lean.Grind WindowShear
universe u
variable {K : Type u} [CommRing K] {N : Nat} {a b : Reader K N} {l : List (Reader K N)}
    (i : Cursor a l) (j : Cursor b l)

theorem equal (h : i.index = j.index) : ∃ e : b = a, e ▸ j = i := by
  induction i generalizing b with
  | here =>
    cases j with
    | here => exact ⟨rfl,rfl⟩
    | later => simp [index] at h
  | later c i ih =>
    cases j with
    | here => simp [index] at h
    | later _ j =>
      obtain ⟨e,r⟩ := ih j (Nat.succ.inj h)
      subst b
      exact ⟨rfl,congrArg (later c) r⟩

variable (ne : i.index ≠ j.index)
include ne

theorem label_replace_other (q : Word l) (x : a.D.Labels) :
    j.label (i.replace q x) = j.label q := by
  induction i with
  | here => cases j with
    | here => exact False.elim (ne rfl)
    | later => rfl
  | later c i ih =>
    cases j with
    | here => rfl
    | later _ j => exact ih j (fun e => ne (congrArg Nat.succ e)) q.2

theorem read_put_other (z : Space l) (x : Local a) :
    j.read (i.put z x) = j.read z := by
  induction i with
  | here => cases j with
    | here => exact False.elim (ne rfl)
    | later => rfl
  | later c i ih =>
    cases j with
    | here => rfl
    | later _ j => exact ih j (fun e => ne (congrArg Nat.succ e)) z.2

theorem commute (z : Space l) (x : Local a) (y : Local b) :
    j.put (i.put z x) y = i.put (j.put z y) x := by
  induction i with
  | here => cases j with
    | here => exact False.elim (ne rfl)
    | later => rfl
  | later c i ih =>
    cases j with
    | here => rfl
    | later _ j =>
      exact congrArg (fun r => (z.1,r)) (ih j (fun e => ne (congrArg Nat.succ e)) z.2)

end ThinMatmul.BlockVariance.Reader.Cursor
