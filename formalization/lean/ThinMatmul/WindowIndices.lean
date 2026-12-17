import ThinMatmul.WindowCalendar

/-!
# Reading one root's timetable

Projecting the global chronological list onto an occurrence gives
exactly its consecutive digits. This also handles roots with no
digits and lists containing several identical roots.
-/
namespace ThinMatmul.BlockVariance.Reader.Cursor
open Lean.Grind
universe u
variable {K : Type u} [CommRing K] {N : Nat} {l : List (Reader K N)}
  {a b : Reader K N}

def slot : {l : List (Reader K N)} → Cursor a l → Event l → Option (Fin a.m)
  | _, .here, ⟨_,.here,k⟩ => some k
  | _, .here, ⟨_,.later _ _,_⟩ => none
  | _, .later _ _, ⟨_,.here,_⟩ => none
  | _, .later _ i, ⟨_,.later _ j,k⟩ => slot i ⟨_,j,k⟩

variable (i : Cursor a l)

@[simp] theorem slot_self (k : Fin a.m) : i.slot ⟨a,i,k⟩ = some k := by
  induction i with
  | here => rfl
  | later _ _ ih => exact ih

theorem slot_eq (e : Event l) (k : Fin a.m) :
    i.slot e = some k ↔ e = ⟨a,i,k⟩ := by
  refine ⟨?_,fun h => h ▸ i.slot_self k⟩
  obtain ⟨b,j,t⟩ := e
  induction i generalizing b with
  | here =>
    cases j with
    | here => intro h; obtain rfl := Option.some.inj h; rfl
    | later => intro h; contradiction
  | later c i ih =>
    cases j with
    | here => intro h; contradiction
    | later _ j => exact fun h => congrArg (Event.later c) (ih b j t h)

@[simp] theorem slot_later (e : Event l) :
    (i.later b).slot (e.later b) = i.slot e := by cases e; rfl

theorem unsorted : (Event.all l).filterMap i.slot = List.finRange a.m := by
  induction i with
  | @here l =>
    rw [Event.all,List.filterMap_append,List.filterMap_map,List.filterMap_map]
    have h : slot (here (l := l) (a := a)) ∘ Event.first a l = some := by funext; rfl
    have nil : (Event.all l).filterMap (slot (.here (a := a)) ∘ Event.later a) = [] := by
      apply List.filterMap_eq_nil_iff.mpr; rintro ⟨_,_,_⟩ _; rfl
    rw [h,nil,List.filterMap_some,List.append_nil]
  | @later l b i ih =>
    rw [Event.all,List.filterMap_append,List.filterMap_map,List.filterMap_map]
    have h : (i.later b).slot ∘ Event.later b = i.slot := funext (slot_later i)
    have nil : (List.finRange b.m).filterMap ((i.later b).slot ∘ Event.first b l) = [] := by
      apply List.filterMap_eq_nil_iff.mpr; intros; rfl
    rw [nil,h,List.nil_append,ih]

theorem timetable (c : Control l) :
    c.calendar.filterMap i.slot = List.finRange a.m := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
  · intros; omega
  · apply List.pairwise_filterMap.mpr
    apply List.Pairwise.imp _ c.ordered
    intro x y le j hj k hk
    obtain rfl := (i.slot_eq x j).mp hj
    obtain rfl := (i.slot_eq y k).mp hk
    change c.clock.time i j ≤ c.clock.time i k at le
    by_cases h : k < j
    · have := c.clock.ordered i k j h; omega
    · omega
  · exact (List.pairwise_lt_finRange _).imp (fun h => by omega)
  · rw [← i.unsorted]; exact c.perm.filterMap _

end ThinMatmul.BlockVariance.Reader.Cursor
