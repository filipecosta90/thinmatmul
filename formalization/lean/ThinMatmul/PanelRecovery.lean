import ThinMatmul.PanelBasics

/-!
# Signed recoveries (Appendix A)

A leaf collects *distinct* labels among compatible words. Small mismatch
sets read one stored marginal per assignment on the mismatch set. Large
sets read direct entries instead. The two branches of a subtraction may
reuse a key. This is why the cost proof counts occurrences.
-/

namespace ThinMatmul.Panel
open Lean.Grind ThinMatmul.DisjointRecovery ThinMatmul.Universal
universe u v
variable {t : Nat} {D I : Type} {U : Type u} {V : Type v}

def clip (F : Mask t) (x : Word t D) : Key t D :=
  fun i => if F i then none else some (x i)

theorem free_clip (F : Mask t) (x : Word t D) : free (clip F x) = F := by
  funext i
  cases h : F i <;> simp [free, clip, h]

theorem clip_eq (F : Mask t) (x y : Word t D) :
    clip F x = clip F y ↔ ∀ i, F i = false → x i = y i := by
  constructor
  · intro h i hi; simpa [clip, hi] using congrFun h i
  · intro h
    funext i
    cases hi : F i
    · simp [clip, hi, h i hi]
    · simp [clip, hi]

def mask (S J : Mask t) : Mask t :=
  if 8 * card J ≤ 3 * t then diff S J else fun _ => false

theorem key_eq_clip (S J : Mask t) : @key t D S J = clip (D := D) (mask S J) := by
  funext x i
  by_cases h : 8 * card J ≤ 3 * t <;> simp [key, clip, mask, h]

/-- A structural property of each read, including repeated reads. -/
def only (P : I → Prop) : Form I → Prop
  | .zero => True
  | .read i => P i
  | .add a b | .sub a b => only P a ∧ only P b

theorem only_sum (P : I → Prop) (l : List I) (h : ∀ i ∈ l, P i) :
    only P (Form.sum l Form.read) := by
  induction l with
  | nil => trivial
  | cons i l ih => exact ⟨h i (by simp), ih (fun j hj => h j (by simp [hj]))⟩

theorem only_mono (P Q : I → Prop) (f : Form I) (h : only P f)
    (imp : ∀ i, P i → Q i) : only Q f := by
  induction f <;> simp only [only] at * <;> grind

theorem only_congr [IntModule U] {P : I → Prop} (f : Form I) (h : only P f)
    (x y : I → U) (agree : ∀ i, P i → x i = y i) :
    linear x f = linear y f := by
  induction f <;> simp only [only, linear] at * <;> grind

theorem through_form [IntModule U] [IntModule V] (f : Form I) (x : I → U)
    (g : U → V) (hg : ∀ a b, g (a+b) = g a + g b) :
    g (linear x f) = linear (fun i => g (x i)) f := by
  have hz : g 0 = 0 := by
    have := hg 0 0
    rw [AddCommMonoid.zero_add] at this
    grind
  have hd : ∀ a b, g (a-b) = g a - g b := by
    intro a b
    have h := hg (a-b) b
    have e : a-b+b = a := by grind
    rw [e] at h
    grind
  induction f <;> simp only [linear, *]

theorem linear_sum [IntModule U] (x : I → U) (l : List I) :
    linear x (Form.sum l Form.read) = total l x := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (x i + ·) ih

def insert (i : Fin t) (J : Mask t) : Mask t := fun j => decide (j = i) || J j

theorem sub_insert {S J : Mask t} (h : sub J S) (i : Fin t) (hi : S i) :
    sub (insert i J) S := by
  intro j hj
  by_cases e : j = i
  · exact e.symm ▸ hi
  · exact h j (by simpa [insert, e] using hj)

theorem compatible_insert (h : Word t D) (S J : Mask t) (i : Fin t) (x : Word t D) :
    compatible h S (insert i J) x ↔ compatible h S J x ∧ x i ≠ h i := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨⟨a,fun j hj => b j (by simp [insert,hj])⟩, b i (by simp [insert])⟩
  · rintro ⟨⟨a,b⟩,c⟩
    refine ⟨a, fun j hj => ?_⟩
    by_cases e : j = i
    · subst j; exact c
    · exact b j (by simpa [insert,e] using hj)

variable [DecidableEq D]

def accept (h : Word t D) (S J : Mask t) (x : Word t D) :=
  decide ((∀ i, S i = false → x i = h i) ∧ (∀ i, J i → x i ≠ h i))

@[simp] theorem accepted (h : Word t D) (S J : Mask t) (x : Word t D) :
    accept h S J x ↔ compatible h S J x := by simp [accept, compatible]

theorem stable (h : Word t D) (S J : Mask t) (x y : Word t D)
    (he : key S J x = key S J y) (hx : accept h S J x) :
    accept h S J y := by
  rw [key_eq_clip, clip_eq] at he
  obtain ⟨out,mis⟩ := (accepted ..).mp hx
  apply (accepted ..).mpr
  constructor
  · intro i hi
    have eq := he i (by unfold mask; split <;> simp [diff, hi])
    exact eq.symm.trans (out i hi)
  · intro i hi
    have eq := he i (by unfold mask; split <;> simp [diff, hi])
    rw [← eq]
    exact mis i hi

/-- The stored value at a key is a sum over its unspecified digits.
A direct entry is the special case of an empty free mask. -/
def marginal [IntModule U] (xs : List (Word t D)) (X : Word t D → U) (k : Key t D) :=
  fiber xs (clip (free k)) X k

def labels (xs : List (Word t D)) (h : Word t D) (S J : Mask t) :=
  image (xs.filter (accept h S J)) (key S J)

theorem labels_use (xs : List (Word t D)) (h : Word t D) (S J : Mask t)
    (hs : sub J S) (k : Key t D) (hk : k ∈ labels xs h S J) : uses h S k := by
  obtain ⟨x,hx,rfl⟩ := (mem_image ..).mp hk
  exact ⟨J,hs,x,(accepted ..).mp (List.mem_filter.mp hx).2,rfl⟩

theorem labels_sum [IntModule U] (xs : List (Word t D)) (h : Word t D) (S J : Mask t)
    (X : Word t D → U) :
    total (labels xs h S J) (marginal xs X) = total (xs.filter (accept h S J)) X := by
  refine Eq.trans ?_ (regroup xs (key S J) (accept h S J) (stable h S J) X)
  apply total_congr
  intro k hk
  obtain ⟨x,_,rfl⟩ := (mem_image ..).mp hk
  simp only [marginal, key_eq_clip, free_clip]

theorem labels_length (alphabet : Schedule D) (xs : List (Word t D))
    (distinct : xs.Nodup) (h : Word t D) (S J : Mask t) :
    (labels xs h S J).length ≤ alphabet.size ^ card S := by
  apply Nat.le_trans (image_length ..)
  apply count_codes alphabet _ (distinct.sublist List.filter_sublist)
    _ (coord S) (fun x _ => coord_len S x)
  intro x hx y hy he
  have ax := ((accepted ..).mp (List.mem_filter.mp hx).2).1
  have ay := ((accepted ..).mp (List.mem_filter.mp hy).2).1
  funext i
  cases hi : S i
  · exact (ax i hi).trans (ay i hi).symm
  · exact (coord_eq ..).mp he i hi

def expand (xs : List (Word t D)) (h : Word t D) (S : Mask t) :
    List (Fin t) → Mask t → Form (Key t D)
  | [], J => Form.sum (labels xs h S J) Form.read
  | i::l, J => .sub (expand xs h S l J) (expand xs h S l (insert i J))

def recover (xs : List (Word t D)) (h : Word t D) (S : Mask t) :=
  expand xs h S ((List.finRange t).filter S) (fun _ => false)

theorem expand_only (xs : List (Word t D)) (h : Word t D) (S : Mask t)
    (l : List (Fin t)) (J : Mask t) (hs : sub J S) (hl : ∀ i ∈ l, S i) :
    only (uses h S) (expand xs h S l J) := by
  induction l generalizing J with
  | nil => exact only_sum _ _ (labels_use xs h S J hs)
  | cons i l ih =>
    have ht : ∀ j ∈ l, S j := fun j hj => hl j (by simp [hj])
    exact ⟨ih _ hs ht, ih _ (sub_insert hs i (hl i (by simp))) ht⟩

theorem recover_uses (xs : List (Word t D)) (h : Word t D) (S : Mask t) :
    only (uses h S) (recover xs h S) :=
  expand_only xs h S _ _ (by intro i hi; contradiction)
    (fun _ hi => (List.mem_filter.mp hi).2)

theorem recover_stored (xs : List (Word t D)) (h : Word t D) (S : Mask t)
    (size : 2 * card S = t) :
    only (fun k => t ≤ 8 * card (free k) ∨ ∃ x : Word t D, k = fun i => some (x i))
      (recover xs h S) :=
  only_mono _ _ _ (recover_uses xs h S) (fun k => stored h S k size)

theorem expand_cost (alphabet : Schedule D) (xs : List (Word t D)) (distinct : xs.Nodup)
    (h : Word t D) (S : Mask t) (l : List (Fin t)) (J : Mask t) :
    (expand xs h S l J).cost + 1 ≤ 2 ^ l.length * (alphabet.size ^ card S + 1) := by
  induction l generalizing J with
  | nil =>
    have H := Form.cost_sum_le (labels xs h S J) Form.read (m := 0) (fun _ => Nat.le_refl _)
    have K := labels_length alphabet xs distinct h S J
    simp only [expand, List.length_nil, Nat.pow_zero, Nat.one_mul] at *
    omega
  | cons i l ih =>
    have H := Nat.add_le_add (ih J) (ih (insert i J))
    rw [expand, Form.cost, List.length_cons, Nat.pow_succ, Nat.mul_right_comm]
    omega

theorem recover_cost (alphabet : Schedule D) (xs : List (Word t D)) (distinct : xs.Nodup)
    (h : Word t D) (S : Mask t) :
    (recover xs h S).cost + 1 ≤ 2 ^ card S * (alphabet.size ^ card S + 1) := by
  have e : ((List.finRange t).filter S).length = card S :=
    List.countP_eq_length_filter.symm
  simpa only [recover, e] using expand_cost alphabet xs distinct h S
    ((List.finRange t).filter S) (fun _ => false)

def equalOn (l : List (Fin t)) (x h : Word t D) := l.all (fun i => decide (x i = h i))

theorem equalOn_iff (l : List (Fin t)) (x h : Word t D) :
    equalOn l x h ↔ ∀ i ∈ l, x i = h i := by simp [equalOn]

variable [IntModule U]

/-- Each subtraction removes exactly the terms with a mismatch at i.
    The unexpanded tail is the product of match indicators in (2). -/
theorem expand_correct (xs : List (Word t D)) (h : Word t D) (S : Mask t)
    (X : Word t D → U) (l : List (Fin t)) (J : Mask t) :
    linear (marginal xs X) (expand xs h S l J) =
      total xs (fun x => if accept h S J x ∧ equalOn l x h then X x else 0) := by
  induction l generalizing J with
  | nil =>
    rw [expand, linear_sum, labels_sum, total_filter]
    apply total_congr
    intro x _
    have h1 : equalOn [] x h := rfl
    split <;> split <;> grind
  | cons i l ih =>
    rw [expand, linear, ih, ih, ← total_sub]
    apply total_congr
    intro x _
    have ha := accepted h S J x
    have hb := accepted h S (insert i J) x
    rw [compatible_insert] at hb
    have eq : equalOn (i::l) x h ↔ x i = h i ∧ equalOn l x h := by
      simp only [equalOn_iff,List.forall_mem_cons]
    split <;> split <;> split <;> grind

/-- A signed sum of stored marginals is exactly the original entry.
    Only h has to occur in the supplied input list. -/
theorem recover_correct (xs : List (Word t D)) (distinct : xs.Nodup)
    (h : Word t D) (mem : h ∈ xs) (S : Mask t) (X : Word t D → U) :
    linear (marginal xs X) (recover xs h S) = X h := by
  rw [recover, expand_correct]
  refine Eq.trans ?_ ((total_delta xs distinct h (X h)).trans (ite_eq_left mem))
  apply total_congr
  intro x _
  have hit : (accept h S (fun _ => false) x ∧
      equalOn ((List.finRange t).filter S) x h) ↔ h = x := by
    rw [accepted, equalOn_iff]
    constructor
    · rintro ⟨⟨out,_⟩,inside⟩
      funext i
      cases hi : S i
      · exact (out i hi).symm
      · exact (inside i (by simp [hi])).symm
    · rintro rfl
      simp [compatible]
  split <;> split <;> grind

end ThinMatmul.Panel
