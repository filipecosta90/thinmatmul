import ThinMatmul.PackedRestrictionTree
import ThinMatmul.PackedHistory

/-!
A copy carries one residue triple per batch. A leg tests only its
own component, computed from its own history and three convolution
rows. Sum the product of the three tests over the reserved copies.
-/
namespace ThinMatmul.PackedRestriction
open Lean.Grind MultiTensor PackedHistory
open ScanCircuit (sumOn sumOn_cons)
attribute [local instance] Semiring.natCast
universe u
variable {K : Type u} [CommRing K] {w : Batch} {l : List Batch}

abbrev Row := Nat → Int
abbrev Slot := Row × Row × Row
abbrev Tag : List Batch → Type
  | [] => Unit
  | _::l => PackedDigit.Triple × Tag l

def tagEq : (l : List Batch) → DecidableEq (Tag l)
  | [] => inferInstanceAs (DecidableEq Unit)
  | _::l =>
    letI := tagEq l
    inferInstanceAs (DecidableEq (PackedDigit.Triple × Tag l))

instance (l : List Batch) : DecidableEq (Tag l) := tagEq l

def tags (B : Nat) : (l : List Batch) → List (Tag l)
  | [] => [()]
  | _::l => PackedDigit.cross (PackedDigit.Sum.schedule B) (tags B l)

theorem tags_length (B : Nat) (l : List Batch) :
    (tags B l).length = (PackedDigit.Sum.schedule B).length ^ l.length := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [tags,PackedDigit.cross_length,ih,List.length_cons,Nat.pow_succ']

theorem tags_nd (B : Nat) (l : List Batch) : (tags B l).Nodup := by
  induction l with
  | nil => simp [tags]
  | cons w l ih => exact PackedDigit.cross_nodup (PackedDigit.copies_nodup _ _ _) ih

def slots (X Y Z : Integers) : Triple Slot :=
  fun a => (X a, Y (a+2), Z (a+1))

def perLeg (B : Nat) (l : List Batch) (a : Fin 3) (p : PackedHistory.Columns) (h : PackedHistory.Rank w)
    (u : Slot) (t : PackedDigit.Triple) : K :=
  if a = w.held then delta (residue B w (xTerm B l w (fun _ => u.1))) t.1
  else if a = w.left then delta (residue B w (yTerm B l p h (fun _ => u.2.1))) t.2.1
  else delta (residue B w (zTerm B l h (fun _ => u.2.2))) t.2.2

def mark (B : Nat) (a : Fin 3) (u : Slot) :
    {l : List Batch} → PackedHistory.Columns → History l → Tag l → K
  | [], _, _, _ => 1
  | _::l, p, (h,x), (t,q) =>
    perLeg B l a p h u t * mark B a u (push B p h) x q

def three (f : Fin 3 → K) := f 0 * f 1 * f 2

theorem rotate (f : Fin 3 → K) (a : Fin 3) : three f = f a * f (a+1) * f (a+2) := by
  have h : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases h with rfl|rfl|rfl
  · rfl
  · change f 0 * f 1 * f 2 = f 1 * f 2 * f 0; grind
  · change f 0 * f 1 * f 2 = f 2 * f 0 * f 1; grind

theorem three_mul (f g : Fin 3 → K) :
    three (fun a => f a * g a) = three f * three g := by
  unfold three; grind

theorem count_delta {I : Type} [DecidableEq I] (s : List I) (i : I) :
    sumOn s (delta i : I → K) = (Nat.cast (s.count i) : K) := by
  induction s with
  | nil => exact Semiring.natCast_zero.symm
  | cons j s ih =>
    rw [sumOn_cons, ih, List.count_cons]
    by_cases e : i = j
    · subst j
      simp only [delta, ↓reduceIte, beq_self_eq_true, Semiring.natCast_succ]
      grind
    · simp [delta, e, Ne.symm e, AddCommMonoid.zero_add]

theorem single (B : Nat) (l : List Batch) (p : PackedHistory.Columns) (r : Triple (PackedHistory.Rank w))
    (X Y Z : Integers) :
    sumOn (PackedDigit.Sum.schedule B) (fun t =>
      three (fun a => perLeg B l a p (r a) (slots X Y Z a) t)) =
    (Nat.cast (surviving B l p (r w.left) (r w.right) X Y Z) : K) := by
  unfold surviving
  rw [← count_delta]
  apply congr_sum
  intro t _
  rw [rotate _ w.held]
  have le : w.left ≠ w.held := (show ∀ a : Fin 3, a+1 ≠ a by decide) _
  have ri : w.right ≠ w.held := (show ∀ a : Fin 3, a+2 ≠ a by decide) _
  have rl : w.right ≠ w.left := (show ∀ a : Fin 3, a+2 ≠ a+1 by decide) _
  have ly : w.left + 2 = w.held := (show ∀ a : Fin 3, a+1+2 = a by decide) _
  have rz : w.right + 1 = w.held := (show ∀ a : Fin 3, a+2+1 = a by decide) _
  change perLeg B l w.held p (r w.held) (slots X Y Z w.held) t *
    perLeg B l w.left p (r w.left) (slots X Y Z w.left) t *
    perLeg B l w.right p (r w.right) (slots X Y Z w.right) t = _
  simp only [perLeg, le, ri, rl, slots, ly, rz, ↓reduceIte]
  rw [Rank.delta_pair, Rank.delta_pair, Semiring.mul_assoc]
  rfl

end ThinMatmul.PackedRestriction
