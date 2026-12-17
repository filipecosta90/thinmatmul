import ThinMatmul.PackedHistoryRank
import ThinMatmul.PackedDigitCopies

/-!
A history records ranks. The active lists are allowed to depend on
every previous exchange set. Only the counts and the held sector must
be fixed before any ranks are chosen.
-/
namespace ThinMatmul.PackedHistory
open PackedDigit
variable {R : Type} {b : Batch} {l : List Batch}

abbrev History : List Batch → Type
  | [] => Unit
  | b::l => Rank b × History l

def all : (l : List Batch) → List (History l)
  | [] => [()]
  | b::l => cross (List.finRange b.M) (all l)

theorem mem_all (x : History l) : x ∈ all l := by
  induction l with
  | nil => cases x; simp [all]
  | cons b l ih =>
    obtain ⟨i, x⟩ := x
    rw [all, mem_cross]
    exact ⟨List.mem_finRange i, ih _⟩

theorem all_length (l : List Batch) : (all l).length = (l.map Batch.M).prod := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [all, cross_length, ih]

theorem all_nd (l : List Batch) : (all l).Nodup := by
  induction l with
  | nil => simp [all]
  | cons b l ih => exact cross_nodup (List.nodup_finRange _) ih

/-- A policy can change the list of active roots after every choice. -/
abbrev Policy (R : Type) : List Batch → Type
  | [] => Unit
  | b::l => Active R b × (List R → Policy R l)

def execute : {l : List Batch} → Policy R l → History l → List (List R)
  | [], _, _ => []
  | _::_, (a, next), (i, x) => a.exchange i :: execute (next (a.exchange i)) x

def Legal : {l : List Batch} → Policy R l → List (List R) → Prop
  | [], _, x => x = []
  | _::_, _, [] => False
  | b::_, (a, next), u::x =>
    u.Sublist a.roots ∧ u.length = b.k ∧ Legal (next u) x

theorem legal_execute (P : Policy R l) (x : History l) : Legal P (execute P x) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨a, next⟩ := P
    obtain ⟨i, x⟩ := x
    exact ⟨(a.legal i).1, (a.legal i).2, ih _ _⟩

theorem execute_injective (P : Policy R l) : Function.Injective (execute P) := by
  induction l with
  | nil => intro x y _; cases x; cases y; rfl
  | cons b l ih =>
    obtain ⟨a, next⟩ := P
    rintro ⟨i, x⟩ ⟨j, y⟩ eq
    obtain ⟨h, e⟩ := List.cons.inj eq
    obtain rfl := a.injective h
    exact congrArg (i, ·) (ih _ e)

theorem execute_surjective (P : Policy R l) (u : List (List R)) (h : Legal P u) :
    ∃ x : History l, execute P x = u := by
  induction l generalizing u with
  | nil => exact ⟨(), Eq.symm h⟩
  | cons b l ih =>
    obtain ⟨a, next⟩ := P
    cases u with
    | nil => exact False.elim h
    | cons v u =>
      obtain ⟨hv, len, h⟩ := h
      obtain ⟨i, rfl⟩ := a.decode hv len
      obtain ⟨x, hx⟩ := ih _ _ h
      exact ⟨(i, x), congrArg (a.exchange i :: ·) hx⟩

/-- Exact number of distinct legal histories of exchange sets. -/
theorem count (P : Policy R l) :
    let choices := (all l).map (execute P)
    choices.Nodup ∧ choices.length = (l.map Batch.M).prod ∧
      ∀ x, x ∈ choices ↔ Legal P x := by
  refine ⟨List.Pairwise.map _ (fun _ _ ne eq => ne (execute_injective _ eq)) (all_nd _),
    by rw [List.length_map, all_length], ?_⟩
  intro u
  rw [List.mem_map]
  constructor
  · rintro ⟨x, _, rfl⟩; exact legal_execute P x
  · intro h
    obtain ⟨x, rfl⟩ := execute_surjective P _ h
    exact ⟨x, mem_all _, rfl⟩

end ThinMatmul.PackedHistory
