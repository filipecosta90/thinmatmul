import ThinMatmul.ReaderSwapKernel
import ThinMatmul.PackedDigitCopies

/-!
# Completing the copy basis

Distinct directions never share a coordinate. Enumerate the ordinary
coordinates by omitting the unit pivots, and identify this list with
the first class. The two enumerations have sizes a₀ and a₁.
-/

namespace ThinMatmul.ReaderSwap
open ThinMatmul.PackedDigit
variable {n : Nat} {second : Bool}

theorem pivot_inj (hn : 0 < n) {i j : Fin (a1 second n)}
    (e : pivot hn i = pivot hn j) : i = j :=
  Fin.ext (congrArg (fun z => z.1.val) e)

theorem low_inj (hn : 0 < n) {i j : Fin n} (e : low hn i = low hn j) : i = j :=
  Fin.ext (Nat.succ.inj (congrArg (fun z => z.1.val) e))

theorem pivot_ne_low (hn : 0 < n) (i : Fin (a1 true n)) (j : Fin n) :
    pivot hn i ≠ low hn j := by
  intro h
  have : n = n-1 := congrArg (fun z => z.2.val) h
  omega

def Support (hn : 0 < n) (i : Fin (a1 second n)) (z : Copy second n) : Prop :=
  pivot hn i = z ∨ (second ∧ z.2.val+1 = n ∧ z.1.val = i.val+1)

theorem disjoint (hn : 0 < n) (i j : Fin (a1 second n)) (z : Copy second n)
    (hi : Support hn i z) (hj : Support hn j z) : i = j := by
  rcases hi with rfl | hi
  · rcases hj with h | h
    · exact (pivot_inj hn h).symm
    · simp [pivot] at h
  rcases hj with rfl | hj
  · simp [pivot] at hi
  exact Fin.ext (by omega)

theorem direction_support {K : Type _} [Lean.Grind.CommRing K]
    (hn : 0 < n) (x : Exchange K second n)
    (z : Copy second n) (k : Fin (n+1)) (h : directions x z k ≠ 0) :
    ∃ i, Support hn i z := by
  rcases supported hn x z k h with ⟨i,e⟩ | ⟨s,e,b⟩
  · exact ⟨i,.inl e⟩
  subst second
  exact ⟨⟨z.1.val-1,show z.1.val-1 < n by omega⟩,.inr ⟨rfl,e,by simp; omega⟩⟩

def allCopies (second : Bool) (n : Nat) : List (Copy second n) :=
  cross (List.finRange (n+1)) (List.finRange (p second n))

@[simp] theorem all_mem (z : Copy second n) : z ∈ allCopies second n :=
  mem_cross.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩

theorem all_nodup (second : Bool) (n : Nat) : (allCopies second n).Nodup :=
  cross_nodup (List.nodup_finRange _) (List.nodup_finRange _)

def pivotList (second : Bool) (hn : 0 < n) : List (Copy second n) :=
  (List.finRange (a1 second n)).map (pivot hn)

theorem pivot_nodup (second : Bool) (hn : 0 < n) : (pivotList second hn).Nodup :=
  List.Pairwise.map _ (fun _ _ ne e => ne (pivot_inj hn e)) (List.nodup_finRange _)

def ordinaryList (second : Bool) (hn : 0 < n) : List (Copy second n) :=
  (allCopies second n).filter (fun z => !decide (z ∈ pivotList second hn))

theorem ordinary_nodup (second : Bool) (hn : 0 < n) : (ordinaryList second hn).Nodup :=
  List.Nodup.sublist List.filter_sublist (all_nodup _ _)

theorem ordinary_mem (hn : 0 < n) (z : Copy second n) :
    z ∈ ordinaryList second hn ↔ ¬∃ i, pivot hn i = z := by
  simp [ordinaryList,pivotList]

theorem ordinary_length (second : Bool) (hn : 0 < n) :
    (ordinaryList second hn).length = a0 second n := by
  let test := fun z => decide (z ∈ pivotList second hn)
  let selected := (allCopies second n).filter test
  have eq : selected.length = (pivotList second hn).length := by
    apply Nat.le_antisymm
    · apply (List.Nodup.sublist List.filter_sublist (all_nodup _ _)).length_le_of_subset
      intro z hz
      exact of_decide_eq_true (List.mem_filter.mp hz).2
    · apply (pivot_nodup _ _).length_le_of_subset
      intro z hz
      exact List.mem_filter.mpr ⟨all_mem z,decide_eq_true hz⟩
  have both : selected.length + (ordinaryList second hn).length =
      (allCopies second n).length := by
    simpa only [List.length_append,selected,ordinaryList,test] using
      (List.filter_append_perm test (allCopies second n)).length_eq
  rw [eq,pivotList,List.length_map,List.length_finRange,
    allCopies,cross_length,List.length_finRange,List.length_finRange,
    Nat.mul_comm,← sizes] at both
  omega

def ordinary (hn : 0 < n) (i : Fin (a0 second n)) : Copy second n :=
  (ordinaryList second hn)[i.val]'(by rw [ordinary_length]; exact i.isLt)

theorem ordinary_inj (hn : 0 < n) {i j : Fin (a0 second n)}
    (e : ordinary hn i = ordinary hn j) : i = j :=
  Fin.ext ((List.Nodup.getElem_inj (ordinary_nodup second hn)).mp e)

theorem ordinary_ne_pivot (hn : 0 < n) (i : Fin (a0 second n)) (j : Fin (a1 second n)) :
    ordinary hn i ≠ pivot hn j := by
  intro h
  have mem : ordinary hn i ∈ ordinaryList second hn := List.getElem_mem _
  exact (ordinary_mem hn _).mp mem ⟨j,h.symm⟩

theorem partition (hn : 0 < n) (z : Copy second n) :
    (∃ i, ordinary hn i = z) ∨ (∃ j, pivot hn j = z) := by
  by_cases h : ∃ j, pivot hn j = z
  · exact .inr h
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp ((ordinary_mem hn z).mpr h)
  exact .inl ⟨⟨i,by rwa [ordinary_length] at hi⟩,e⟩

end ThinMatmul.ReaderSwap
