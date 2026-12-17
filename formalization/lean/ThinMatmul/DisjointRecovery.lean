import Std

/-!
# Disjoint recovery in Appendix A

Digit sets are Boolean masks on Fin t. A stored coordinate fixes some
digits and leaves the others free. The coordinate with all digits fixed
is a direct entry. Different terms of one recovery may read an entry
repeatedly; disjointness refers to distinct choices of S for the same h.
-/

namespace ThinMatmul.DisjointRecovery
open Lean.Grind
universe u v
variable {t : Nat} {D : Type u} {K : Type v}

abbrev Mask (t : Nat) := Fin t → Bool
abbrev Word (t : Nat) (D : Type u) := Fin t → D
abbrev Key (t : Nat) (D : Type u) := Fin t → Option D

def card (S : Mask t) := (List.finRange t).countP S

def diff (S T : Mask t) : Mask t := fun i => S i && !T i

def sub (J S : Mask t) : Prop := ∀ i, J i → S i

/-- A term indexed by J reads the mismatching values of J and fixes the
    digits outside S to the target word h. -/
def compatible (h : Word t D) (S J : Mask t) (x : Word t D) : Prop :=
  (∀ i, S i = false → x i = h i) ∧ (∀ i, J i → x i ≠ h i)

/-- Keep a marginal for 8 |J| ≤ 3t and use direct entries otherwise. -/
def key (S J : Mask t) (x : Word t D) : Key t D :=
  fun i => if 8 * card J ≤ 3 * t ∧ diff S J i then none else some (x i)

def uses (h : Word t D) (S : Mask t) (k : Key t D) : Prop :=
  ∃ J, sub J S ∧ ∃ x, compatible h S J x ∧ key S J x = k

def free (k : Key t D) : Mask t := fun i => (k i).isNone

def signature [DecidableEq D] (h : Word t D) (k : Key t D) : Mask t :=
  fun i => decide (k i ≠ some (h i))

theorem partition (S T : Mask t) :
    card (diff S T) + card (fun i => S i && T i) = card S := by
  unfold card
  induction List.finRange t with
  | nil => rfl
  | cons i l ih =>
    cases a : S i <;> cases b : T i <;>
      simp only [List.countP_cons, diff, a, b] at * <;> simp_all <;> omega

theorem monotone {S T : Mask t} (h : sub S T) : card S ≤ card T :=
  List.countP_mono_left (fun i _ => h i)

theorem diff_size {S J : Mask t} (hs : sub J S) :
    card (diff S J) + card J = card S := by
  have e : (fun i => S i && J i) = J := by
    funext i
    cases hj : J i
    · simp
    · simp [hs i hj]
  simpa only [e] using partition S J

/-- The free set has at least t/8 coordinates, or the key is direct. -/
theorem stored (h : Word t D) (S : Mask t) (k : Key t D)
    (size : 2 * card S = t) (hk : uses h S k) :
    t ≤ 8 * card (free k) ∨ ∃ x : Word t D, k = fun i => some (x i) := by
  obtain ⟨J, hJ, x, _, rfl⟩ := hk
  by_cases hb : 8 * card J ≤ 3 * t
  · left
    have e : free (key S J x) = diff S J := by
      funext i
      cases h : diff S J i <;> simp [free, key, hb, h]
    rw [e]
    have := diff_size hJ
    omega
  · right
    exact ⟨x, by funext i; simp [key, hb]⟩

variable [DecidableEq D]

/-- In a marginal the free digits and differing fixed digits give all of S.
    For a direct entry they give a subset containing J. -/
theorem signature_bounds (h : Word t D) (S : Mask t) (k : Key t D)
    (pos : 0 < t) (size : 2 * card S = t) (hk : uses h S k) :
    sub (signature h k) S ∧ 3*t < 8 * card (signature h k) := by
  obtain ⟨J, hJ, x, ⟨hout,hneq⟩, rfl⟩ := hk
  have contained : sub (signature h (key S J x)) S := by
    intro i hi
    cases hs : S i
    · simp [signature, key, diff, hs, hout i hs] at hi
    · rfl
  refine ⟨contained, ?_⟩
  by_cases hb : 8 * card J ≤ 3*t
  · have large : sub S (signature h (key S J x)) := by
      intro i hi
      cases hj : J i
      · simp [signature, key, hb, diff, hi, hj]
      · simp [signature, key, diff, hj, hneq i hj]
    have := monotone large
    omega
  · have large : sub J (signature h (key S J x)) := by
      intro i hi
      simp [signature, key, hb, hneq i hi]
    have := monotone large
    omega

/-- Under the distance assumption of Appendix A, two chosen sets cannot
    use one stored coordinate for the same target. -/
theorem disjoint (h : Word t D) (S T : Mask t) (k : Key t D)
    (pos : 0 < t) (sizeS : 2 * card S = t) (sizeT : 2 * card T = t)
    (sep : t ≤ 8 * card (diff S T)) (hs : uses h S k) (ht : uses h T k) :
    False := by
  obtain ⟨subS,large⟩ := signature_bounds h S k pos sizeS hs
  have subT := (signature_bounds h T k pos sizeT ht).1
  have bound : card (signature h k) ≤ card (fun i => S i && T i) :=
    monotone (fun i hi => by simp [subS i hi, subT i hi])
  have := partition S T
  omega

end ThinMatmul.DisjointRecovery
