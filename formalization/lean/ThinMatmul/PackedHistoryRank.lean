import Std

/-!
Lexicographic ranks for the exchange sets of Appendix F. Active roots
are ordered by their current position in the list. At the first
different position the subset containing that root comes first.
-/
namespace ThinMatmul.PackedHistory

variable {R : Type} {n k : Nat} {l u v : List R}

/-- Pascal's recurrence, with impossible choices counted as zero. -/
def bin : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => bin n k + bin n (k+1)

theorem bin_pos (fit : k ≤ n) : 0 < bin n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact Nat.zero_lt_one
  | succ n ih =>
    cases k with
    | zero => simp [bin]
    | succ k => rw [bin]; exact Nat.add_pos_left (ih (by omega)) _

theorem bin_le (n k : Nat) : bin n k ≤ 2^n := by
  induction n generalizing k with
  | zero => cases k <;> simp [bin]
  | succ n ih =>
    cases k with
    | zero => rw [bin]; exact Nat.two_pow_pos _
    | succ k =>
      rw [bin, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add (ih _) (ih _)

def subsets : List R → Nat → List (List R)
  | _, 0 => [[]]
  | [], _+1 => []
  | a::l, k+1 => (subsets l k).map (a :: ·) ++ subsets l (k+1)

theorem subsets_length (l : List R) (k : Nat) : (subsets l k).length = bin l.length k := by
  induction l generalizing k with
  | nil => cases k <;> simp [subsets, bin]
  | cons a l ih => cases k <;> simp [subsets, ih, bin]

theorem mem_subsets : u ∈ subsets l k ↔ u.Sublist l ∧ u.length = k := by
  induction l generalizing k u with
  | nil => cases k <;> simp [subsets] <;> grind
  | cons a l ih =>
    cases k with
    | zero => simp [subsets]; exact fun h => h ▸ List.nil_sublist _
    | succ k =>
      rw [subsets, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨v, hv, rfl⟩ | h)
        · obtain ⟨hv, len⟩ := ih.mp hv
          exact ⟨hv.cons_cons _, by simp [len]⟩
        · exact ⟨(ih.mp h).1.cons _, (ih.mp h).2⟩
      · rintro ⟨h, hu⟩
        cases h with
        | cons _ h => exact .inr (ih.mpr ⟨h, hu⟩)
        | cons_cons _ h => exact .inl ⟨_, ih.mpr ⟨h, by simpa using hu⟩, rfl⟩

inductive Earlier : List R → List R → List R → Prop
  | first (a : R) {l u v} (h : List.Sublist v l) : Earlier (a::l) (a::u) v
  | take (a : R) {l u v} (h : Earlier l u v) : Earlier (a::l) (a::u) (a::v)
  | skip (a : R) {l u v} (h : Earlier l u v) : Earlier (a::l) u v

theorem Earlier.ne (h : Earlier l u v) (nd : l.Nodup) : u ≠ v := by
  induction h with
  | first a h =>
    intro eq
    exact (List.nodup_cons.mp nd).1 (h.subset (eq ▸ List.mem_cons_self))
  | take a _ ih => exact fun eq => ih (List.nodup_cons.mp nd).2 (List.cons.inj eq).2
  | skip a _ ih => exact ih (List.nodup_cons.mp nd).2

theorem subsets_order (l : List R) (k : Nat) : (subsets l k).Pairwise (Earlier l) := by
  induction l generalizing k with
  | nil => cases k <;> simp [subsets]
  | cons a l ih =>
    cases k with
    | zero => simp [subsets]
    | succ k =>
      rw [subsets, List.pairwise_append]
      refine ⟨(ih k).map _ (fun _ _ => .take a), (ih (k+1)).imp (.skip a), ?_⟩
      intro u hu v hv
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu
      exact .first _ (mem_subsets.mp hv).1

theorem nested (nd : l.Nodup) (su : u.Sublist l) (sv : v.Sublist l) (sub : u ⊆ v) :
    u.Sublist v := by
  induction l generalizing u v with
  | nil => simp_all
  | cons a l ih =>
    obtain ⟨ha, nd⟩ := List.nodup_cons.mp nd
    cases su with
    | cons _ su =>
      cases sv with
      | cons _ sv => exact ih nd su sv sub
      | cons_cons _ sv =>
        apply List.Sublist.cons
        apply ih nd su sv
        intro x hx
        exact (List.mem_cons.mp (sub hx)).resolve_left fun eq => ha (eq ▸ su.subset hx)
    | cons_cons _ su =>
      cases sv with
      | cons _ sv => exact (ha (sv.subset (sub List.mem_cons_self))).elim
      | cons_cons _ sv =>
        apply List.Sublist.cons_cons
        apply ih nd su sv
        intro x hx
        exact (List.mem_cons.mp (sub (List.mem_cons_of_mem a hx))).resolve_left
          fun eq => ha (eq ▸ su.subset hx)

structure Batch where
  s : Nat
  k : Nat
  fit : k ≤ s
  held : Fin 3

def Batch.M (b : Batch) := bin b.s b.k
abbrev Rank (b : Batch) := Fin b.M

structure Active (R : Type) (b : Batch) where
  roots : List R
  distinct : roots.Nodup
  size : roots.length = b.s

namespace Active
variable {b : Batch} (A : Active R b)

theorem size_eq : (subsets A.roots b.k).length = b.M := by
  rw [subsets_length, A.size]; rfl

def exchange (i : Rank b) : List R :=
  (subsets A.roots b.k)[i.val]'(A.size_eq.symm ▸ i.isLt)

theorem legal (i : Rank b) :
    (A.exchange i).Sublist A.roots ∧ (A.exchange i).length = b.k :=
  mem_subsets.mp (List.getElem_mem _)

theorem earlier {i j : Rank b} (lt : i < j) :
    Earlier A.roots (A.exchange i) (A.exchange j) :=
  List.pairwise_iff_getElem.mp (subsets_order _ _) _ _ _ _ lt

theorem injective : Function.Injective A.exchange := by
  intro i j eq
  rcases Nat.lt_trichotomy i.val j.val with lt|h|lt
  · exact ((A.earlier lt).ne A.distinct eq).elim
  · exact Fin.ext h
  · exact ((A.earlier lt).ne A.distinct eq.symm).elim

theorem decode (sub : u.Sublist A.roots) (len : u.length = b.k) :
    ∃ i : Rank b, A.exchange i = u := by
  obtain ⟨i, hi⟩ := List.get_of_mem (mem_subsets.mpr ⟨sub, len⟩)
  exact ⟨⟨i.val, by rw [← A.size_eq]; exact i.isLt⟩, hi⟩

/-- A nonzero triangular block can only compare equal reader ranks. -/
theorem agree {i j : Rank b} (triangular : A.exchange j ⊆ A.exchange i) : i = j := by
  apply A.injective
  exact ((nested A.distinct (A.legal j).1 (A.legal i).1 triangular).eq_of_length
    ((A.legal j).2.trans (A.legal i).2.symm)).symm

end Active
end ThinMatmul.PackedHistory
