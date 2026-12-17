import ThinMatmul.DisjointRecovery
import ThinMatmul.WeightedRows
import ThinMatmul.Universal

/-!
# Finite sums and digit coordinates for the narrow panel

All index lists are explicit. Grouping a sum by a label reads a single
marginal per *distinct* label, irrespective of the size of its fiber.
-/

namespace ThinMatmul.Panel
open Lean.Grind ThinMatmul.DisjointRecovery ThinMatmul.WeightedRows
universe u v
variable {I J : Type} {U : Type u} {V : Type v}

instance decWord {t : Nat} {D : Type} [DecidableEq D] : DecidableEq (Fin t → D) :=
  fun x y => if h : ∀ i, x i = y i then isTrue (funext h)
    else isFalse fun e => h fun i => congrFun e i

def uniq [DecidableEq I] : List I → List I
  | [] => []
  | i::l => if i ∈ l then uniq l else i :: uniq l

theorem mem_uniq [DecidableEq I] (l : List I) (i : I) :
    i ∈ uniq l ↔ i ∈ l := by
  induction l with
  | nil => simp [uniq]
  | cons a l ih => rw [uniq]; split <;> simp [ih] <;> grind

theorem uniq_nodup [DecidableEq I] (l : List I) : (uniq l).Nodup := by
  induction l with
  | nil => simp [uniq]
  | cons a l ih => rw [uniq]; split <;> simp_all [mem_uniq]

theorem uniq_length [DecidableEq I] (l : List I) : (uniq l).length ≤ l.length :=
  (uniq_nodup l).length_le_of_subset fun i hi => (mem_uniq l i).mp hi

def image [DecidableEq J] (l : List I) (f : I → J) := uniq (l.map f)

theorem mem_image [DecidableEq J] (l : List I) (f : I → J) (j : J) :
    j ∈ image l f ↔ ∃ i ∈ l, f i = j := by simp [image, mem_uniq]

theorem image_length [DecidableEq J] (l : List I) (f : I → J) :
    (image l f).length ≤ l.length := by simpa [image] using uniq_length (l.map f)

section Sum
variable [IntModule U]

def total (l : List I) (f : I → U) : U := (l.map f).sum

@[simp] theorem total_nil (f : I → U) : total [] f = 0 := rfl
@[simp] theorem total_cons (i : I) (l : List I) (f : I → U) :
    total (i::l) f = f i + total l f := rfl

theorem total_congr {f g : I → U} (l : List I) (h : ∀ i ∈ l, f i = g i) :
    total l f = total l g := congrArg List.sum (List.map_congr_left h)

theorem total_zero (l : List I) : total l (fun _ => (0 : U)) = 0 := by
  induction l <;> simp [*, AddCommMonoid.zero_add]

theorem total_add (l : List I) (f g : I → U) :
    total l (fun i => f i + g i) = total l f + total l g := by
  induction l <;> simp only [total_cons, total_nil, *] <;> grind

theorem total_sub (l : List I) (f g : I → U) :
    total l (fun i => f i - g i) = total l f - total l g := by
  induction l <;> simp only [total_cons, total_nil, *] <;> grind

theorem through_total [IntModule V] (l : List I) (f : I → U)
    (g : U → V) (hg : ∀ a b, g (a+b) = g a + g b) :
    g (total l f) = total l (fun i => g (f i)) := by
  induction l with
  | nil => have := hg 0 0; simp [AddCommMonoid.add_zero] at *; grind
  | cons i l ih => rw [total_cons, hg, ih, total_cons]

theorem exchange (l : List I) (m : List J) (f : I → J → U) :
    total l (fun i => total m (f i)) =
      total m (fun j => total l (fun i => f i j)) := by
  induction l with
  | nil => simp [total_zero]
  | cons i l ih => simp only [total_cons, total_add, ih]

theorem total_filter (l : List I) (p : I → Bool) (f : I → U) :
    total (l.filter p) f = total l (fun i => if p i then f i else 0) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases h : p i <;> simp [h, ih, AddCommMonoid.zero_add]

theorem total_delta [DecidableEq I] (l : List I) (nodup : l.Nodup)
    (i : I) (x : U) :
    total l (fun j => if i = j then x else 0) = if i ∈ l then x else 0 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj, h⟩ := List.nodup_cons.mp nodup
    by_cases eq : i = j
    · subst j; simp [ih h, hj, AddCommMonoid.add_zero]
    · simp [ih h, eq, AddCommMonoid.zero_add]

def fiber [DecidableEq J] (l : List I) (f : I → J) (x : I → U) (j : J) :=
  total l (fun i => if f i = j then x i else 0)

/-- Each label present in the selected part occurs once. If the filter
    depends only on the label, the marginal may use the full input. -/
theorem regroup [DecidableEq J] (l : List I) (f : I → J) (p : I → Bool)
    (stable : ∀ i j, f i = f j → p i → p j) (x : I → U) :
    total (image (l.filter p) f) (fiber l f x) = total (l.filter p) x := by
  unfold fiber
  rw [exchange (image (l.filter p) f) l (fun j i => if f i = j then x i else 0),
    total_filter]
  apply total_congr
  intro i hi
  rw [total_delta (image (l.filter p) f) (uniq_nodup _)]
  have iff : f i ∈ image (l.filter p) f ↔ p i := by
    rw [mem_image]
    constructor
    · rintro ⟨j,hj,h⟩
      exact stable j i h (List.mem_filter.mp hj).2
    · exact fun hp => ⟨i,List.mem_filter.mpr ⟨hi,hp⟩, rfl⟩
  simp only [iff]

end Sum

variable {t : Nat} {D : Type}

theorem word_length (l : List D) (d : Nat) :
    (words l d).length = l.length ^ d := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    simp [words, List.length_flatMap, List.map_const', List.sum_replicate_nat,
      ih, Nat.pow_succ, Nat.mul_comm]

def indices (alphabet : Schedule D) (t : Nat) : List (Word t D) :=
  (words alphabet.entries t).attach.map fun w i =>
    w.val[i.val]'(by rw [((mem_words _ _ _).mp w.property).1]; exact i.isLt)

theorem indices_roundtrip (alphabet : Schedule D) (t : Nat) :
    (indices alphabet t).map List.ofFn = words alphabet.entries t := by
  unfold indices
  rw [List.map_map]
  refine Eq.trans ?_ (List.attach_map_subtype_val _)
  apply List.map_congr_left
  intro w _
  obtain ⟨l, h⟩ := w
  have hl := ((mem_words _ _ _).mp h).1
  subst t
  exact List.ofFn_getElem

theorem indices_size (alphabet : Schedule D) (t : Nat) :
    (indices alphabet t).length = alphabet.size ^ t := by
  simpa only [List.length_map, word_length, Schedule.size] using
    congrArg List.length (indices_roundtrip alphabet t)

theorem indices_cover (alphabet : Schedule D) (x : Word t D) :
    x ∈ indices alphabet t := by
  have hw : List.ofFn x ∈ words alphabet.entries t :=
    (mem_words ..).mpr ⟨List.length_ofFn, fun i _ => alphabet.covers i⟩
  rw [← indices_roundtrip] at hw
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp hw
  suffices z = x from this ▸ hz
  funext i
  have h : i.val < (List.ofFn z).length := by simp
  have k : i.val < (List.ofFn x).length := by simp
  have e : (List.ofFn z)[i.val] = (List.ofFn x)[i.val] := by simp [eq]
  simpa only [List.getElem_ofFn, Fin.eta] using e

theorem indices_nodup (alphabet : Schedule D) (nodup : alphabet.entries.Nodup) (t : Nat) :
    (indices alphabet t).Nodup := by
  have h := words_nodup _ nodup t
  rw [← indices_roundtrip, List.Nodup, List.pairwise_map] at h
  exact h.imp fun a eq => a (congrArg _ eq)

def coord (S : Mask t) (x : Word t D) := ((List.finRange t).filter S).map x

theorem coord_eq (S : Mask t) (x y : Word t D) :
    coord S x = coord S y ↔ ∀ i, S i → x i = y i := by
  simp [coord, List.map_inj_left]

theorem coord_len (S : Mask t) (x : Word t D) :
    (coord S x).length = card S := by simp [coord, card, List.countP_eq_length_filter]

/-- Injecting into lists of the specified length gives a power bound.
    It only requires a finite enumeration of the digit alphabet. -/
theorem count_codes (alphabet : Schedule D) (l : List I) (distinct : l.Nodup)
    (d : Nat) (code : I → List D) (length : ∀ i ∈ l, (code i).length = d)
    (inj : ∀ i ∈ l, ∀ j ∈ l, code i = code j → i = j) :
    l.length ≤ alphabet.size ^ d := by
  have hn : (l.map code).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {a b} ha hb he h => he (inj a ha b hb h)) distinct
  have hs : l.map code ⊆ words alphabet.entries d := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    exact (mem_words ..).mpr ⟨length i hi, fun x _ => alphabet.covers x⟩
  simpa only [List.length_map, word_length, Schedule.size] using hn.length_le_of_subset hs

end ThinMatmul.Panel
