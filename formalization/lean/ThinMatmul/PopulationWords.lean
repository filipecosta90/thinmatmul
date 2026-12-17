import ThinMatmul.PopulationCounts
import ThinMatmul.InterpolateSize

/-!
An exact count for the permutation classes used by Interpolate.batch.
Enumerate distinct possible first letters. Deleting one occurrence
of that letter divides the factorial denominator by its multiplicity.
-/
namespace ThinMatmul.Population
open Interpolate Panel

abbrev Letters := List (Fin 4)
def alphabet : Letters := [0,1,2,3]
theorem alphabet_all (a : Fin 4) : a ∈ alphabet := by
  have : ∀ a : Fin 4, a ∈ alphabet := by decide
  exact this a

def arrangements : Nat → Letters → List Letters
  | 0, _ => [[]]
  | n+1, l => alphabet.flatMap fun a =>
    if a ∈ l then (arrangements n (l.erase a)).map (a :: ·) else []

theorem arrangement_spec {n : Nat} {l : Letters} (e : l.length = n) (v : Letters) :
    v ∈ arrangements n l ↔ v.Perm l := by
  induction n generalizing l v with
  | zero =>
    have h := List.eq_nil_of_length_eq_zero e
    simp [h,arrangements]
  | succ n ih =>
    rw [arrangements,List.mem_flatMap]
    constructor
    · rintro ⟨a,_,hv⟩
      split at hv
      · rename_i ha
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
        have he : (l.erase a).length = n := by rw [List.length_erase_of_mem ha,e,Nat.add_sub_cancel]
        exact (List.Perm.cons a ((ih he _).mp hw)).trans (List.perm_cons_erase ha).symm
      · contradiction
    · intro h
      cases v with
      | nil => have := h.length_eq; simp_all
      | cons a v =>
        have ha : a ∈ l := h.mem_iff.mp (by simp)
        refine ⟨a,alphabet_all a,?_⟩
        rw [ite_eq_left ha]
        have he : (l.erase a).length = n := by rw [List.length_erase_of_mem ha,e,Nat.add_sub_cancel]
        exact List.mem_map.mpr ⟨v,(ih he v).mpr ((h.trans (List.perm_cons_erase ha)).cons_inv),rfl⟩

theorem arrangements_nodup (n : Nat) (l : Letters) : (arrangements n l).Nodup := by
  induction n generalizing l with
  | zero => simp [arrangements]
  | succ n ih =>
    rw [arrangements,List.Nodup,List.pairwise_flatMap]
    constructor
    · intro a _
      split
      · exact List.Pairwise.map _ (fun _ _ h e => h (List.cons.inj e).2) (ih _)
      · exact .nil
    · apply List.Pairwise.imp _ (show alphabet.Nodup by decide)
      intro a b ne v hv w hw
      split at hv <;> try contradiction
      split at hw <;> try contradiction
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
      exact fun e => ne (List.cons.inj e).1

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def denominator (l : Letters) :=
  fact (l.count 0) * fact (l.count 1) * fact (l.count 2) * fact (l.count 3)

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.mul_pos (by omega) ih

theorem count_sum (l : Letters) :
    l.count 0 + l.count 1 + l.count 2 + l.count 3 = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by simpa [alphabet] using alphabet_all a
    rcases h with rfl|rfl|rfl|rfl <;> simp <;> omega

theorem denominator_erase {l : Letters} {a : Fin 4} (ha : a ∈ l) :
    denominator l = l.count a * denominator (l.erase a) := by
  have e : fact (l.count a) = l.count a * fact (l.count a - 1) := by
    have h := List.count_pos_iff.mpr ha
    generalize l.count a = k at *
    cases k with
    | zero => omega
    | succ k => rfl
  have h : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by simpa [alphabet] using alphabet_all a
  rcases h with rfl|rfl|rfl|rfl <;> simp [denominator,e] <;> grind

theorem arrangements_count {n : Nat} {l : Letters} (he : l.length = n) :
    (arrangements n l).length * denominator l = fact n := by
  induction n generalizing l with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero he]
    rfl
  | succ n ih =>
    let part := fun a => if a ∈ l then (arrangements n (l.erase a)).map (a :: ·) else []
    have local_count (a : Fin 4) : (part a).length * denominator l = l.count a * fact n := by
      by_cases h : a ∈ l
      · have hl : (l.erase a).length = n := by rw [List.length_erase_of_mem h,he,Nat.add_sub_cancel]
        simp only [part,ite_eq_left h,List.length_map,denominator_erase h,← ih hl]
        grind
      · simp [part,h,List.count_eq_zero_of_not_mem h]
    change (alphabet.flatMap part).length * _ = _
    simp only [List.length_flatMap,alphabet,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero,Nat.add_mul,local_count]
    rw [fact,← he,← count_sum]
    grind

theorem labels_represent {s : Nat} (l : Letters) (h : l.length = s) :
    ∃ w : Labels s, List.ofFn w = l := by
  subst s
  exact ⟨fun i => l.get i, by apply List.ext_getElem <;> simp⟩

theorem exact_words {s : Nat} (w : Labels s) :
    (typeWords w).length = (arrangements s (List.ofFn w)).length := by
  have nd : ((typeWords w).map List.ofFn).Nodup :=
    List.Pairwise.map _ (fun _ _ ne e => ne (ofFn_inj e)) (type_words w).1
  have p : ((typeWords w).map List.ofFn).Perm (arrangements s (List.ofFn w)) := by
    apply (List.perm_ext_iff_of_nodup nd (arrangements_nodup _ _)).mpr
    intro l
    rw [arrangement_spec (by simp),List.mem_map]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ((type_words w).2.2 v).mp hv
    · intro hl
      obtain ⟨v,rfl⟩ := labels_represent l (hl.length_eq.trans List.length_ofFn)
      exact ⟨v,((type_words w).2.2 v).mpr hl,rfl⟩
  have eq := p.length_eq
  rw [List.length_map] at eq
  exact eq

theorem word_count {s : Nat} (w : Labels s) :
    (typeWords w).length * denominator (List.ofFn w) = fact s := by
  rw [exact_words w]
  exact arrangements_count List.length_ofFn

theorem counts_labels {s : Nat} {c : Counts} (h : c.Fits s) :
    ∃ w : Labels s, (List.ofFn w).count 0 = c.first s ∧
      (List.ofFn w).count 1 = c.middle ∧ (List.ofFn w).count 2 = c.middle ∧
      (List.ofFn w).count 3 = c.exchange := by
  let l : Letters := List.replicate (c.first s) 0 ++ List.replicate c.middle 1 ++
    List.replicate c.middle 2 ++ List.replicate c.exchange 3
  have len : l.length = s := by simpa [l,Nat.add_assoc] using counts_sum h
  obtain ⟨w,hw⟩ := labels_represent l len
  refine ⟨w,?_⟩
  simp [hw,l,List.count_replicate]

end ThinMatmul.Population
