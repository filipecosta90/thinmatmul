import ThinMatmul.WindowControl
import ThinMatmul.ReaderPolicySplit

/-!
# One operation per reserved digit

Enumerate occurrences, including repeated copies of a reader. A batch
tie is broken by root position. The clock never ties two digits at the
same root.
-/
namespace ThinMatmul.BlockVariance.Reader
open Lean.Grind
universe u
variable {K : Type u} [CommRing K] {N : Nat} {l : List (Reader K N)}

namespace Event
def later (a : Reader K N) (e : Event l) : Event (a::l) :=
  ⟨e.root,.later a e.atRoot,e.digit⟩

def first (a : Reader K N) (l : List (Reader K N)) (k : Fin a.m) : Event (a::l) :=
  ⟨a,.here,k⟩

def all : (l : List (Reader K N)) → List (Event l)
  | [] => []
  | a::l => (List.finRange a.m).map (first a l) ++ (all l).map (later a)

theorem covered (e : Event l) : e ∈ all l := by
  obtain ⟨a,i,k⟩ := e
  induction i with
  | here => rw [all]; exact List.mem_append_left _ (List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩)
  | later b i ih => rw [all]; exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem unique (l : List (Reader K N)) : (all l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [all,List.Nodup,List.pairwise_append,List.pairwise_map,List.pairwise_map]
    refine ⟨?_,?_,?_⟩
    · apply (List.nodup_finRange a.m).imp
      intro x y h eq
      exact h (Fin.ext (congrArg (fun e => e.digit.val) eq))
    · apply ih.imp
      rintro ⟨b,i,k⟩ ⟨c,j,t⟩ ne eq
      simp only [later,mk.injEq] at eq
      exact ne (by cases eq.1; simp_all)
    · intro x hx y hy eq
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hy
      exact Nat.zero_ne_add_one _ (congrArg (fun e => e.atRoot.index) eq)

theorem digit_length {m : Nat} (D : ReaderResidue.Digits N m) : D.moves.length = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [ReaderResidue.Digits.moves,List.length_cons,ih]

theorem length (l : List (Reader K N)) : (all l).length = (moves l).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [all,List.length_append,List.length_map,List.length_map,List.length_finRange,ih]
    simp only [moves,List.flatMap_cons,List.length_append,digit_length]

end Event

namespace Control
variable (c : Control l)
def before (a b : Event l) : Bool :=
  decide (c.time a < c.time b ∨ c.time a = c.time b ∧ a.atRoot.index ≤ b.atRoot.index)

def calendar := (Event.all l).mergeSort c.before

theorem perm : c.calendar.Perm (Event.all l) := List.mergeSort_perm _ _

theorem sorted : c.calendar.Pairwise (fun a b => c.before a b = true) := by
  apply List.pairwise_mergeSort
  · simp only [before,decide_eq_true_eq]; intros; omega
  · simp only [before,Bool.or_eq_true,decide_eq_true_eq]; intros; omega

theorem ordered : c.Ordered c.calendar :=
  c.sorted.imp fun {_ _} h => by simp only [before,decide_eq_true_eq] at h; omega

theorem exact_once : c.calendar.Nodup ∧ ∀ e, e ∈ c.calendar :=
  ⟨c.perm.nodup_iff.mpr (Event.unique l), fun e => c.perm.mem_iff.mpr e.covered⟩

theorem size : c.calendar.length = (moves l).length :=
  c.perm.length_eq.trans (Event.length l)
end Control
end ThinMatmul.BlockVariance.Reader

namespace ThinMatmul.ReaderPolicy.Setup
open Lean.Grind BlockVariance BlockVariance.Reader
universe u
variable {K : Type u} [CommRing K] {N : Nat} {l : List (Reader K N)}

def control (s : Setup l) : Control l where
  clock := s.layout
  select e := s.select e.atRoot e.digit
  on_digit e := s.select_k e.atRoot e.digit
  stable e f le q x agree := s.unchanged e.atRoot e.digit f.atRoot f.digit q x agree le

end ThinMatmul.ReaderPolicy.Setup
