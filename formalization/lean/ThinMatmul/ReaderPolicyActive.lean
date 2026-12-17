import ThinMatmul.ReaderPolicyRows

/-!
# Preservation of a history across a digit change

A changed active digit affects only later alignments. Replacing all
the digits on one root by values from any other valid word for the
same history preserves validity, even when the root is repeated.
-/
namespace ThinMatmul.ReaderPolicy
open PackedHistory
variable {R : Type} {l : List Batch}

theorem matches_of_branches (a : Fin 3) (h : Held) (x y : Bits R)
    (P : Policy R l) (w : History l) (t : Nat)
    (valid : Matches a h x P w t) (read : Branches a y P w t) : Matches a h y P w t := by
  induction l generalizing t with
  | nil => trivial
  | cons b l ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨r,w⟩ := w
    exact ⟨valid.1,read.1,ih _ _ _ valid.2.2 read.2⟩

end ThinMatmul.ReaderPolicy

namespace ThinMatmul.ReaderPolicy.Setup
open Lean.Grind BlockVariance BlockVariance.Reader PackedHistory
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a b : Reader K N} (s : Setup l)

theorem aligned_iff_change (i : Cursor a l) (k : Fin a.m) (j : Cursor b l) (t : Fin b.m)
    (q : Word l) (x : a.D.Labels) (w : History s.batches) (agree : i.Agrees k q x)
    (le : s.layout.time j t ≤ s.layout.time i k) :
    s.Aligned j t (j.label (i.replace q x)) w ↔ s.Aligned j t (j.label q) w := by
  have e (m : Fin b.m) (lt : m < t) :
      (j.label (i.replace q x) m).fst = (j.label q m).fst :=
    s.layout.before_replace i k q x agree j m (Nat.lt_of_lt_of_le (s.layout.ordered j m t lt) le)
  constructor
  · intro h m lt; rw [← e m lt]; exact h m lt
  · intro h m lt; rw [e m lt]; exact h m lt

theorem aligned_change (i : Cursor a l) (k : Fin a.m) (j : Cursor b l) (t : Fin b.m)
    (q : Word l) (x : a.D.Labels) (w : History s.batches) (agree : i.Agrees k q x)
    (le : s.layout.time j t ≤ s.layout.time i k)
    (h : s.Aligned j t (j.label (i.replace q x)) w) : s.Aligned j t (j.label q) w :=
  (s.aligned_iff_change i k j t q x w agree le).mp h

theorem valid_replace (i : Cursor a l) (q q' : Word l) (w : History s.batches)
    (e : s.Valid q w) (e' : s.Valid q' w) :
    s.Valid (i.replace q (i.label q')) w := by
  apply matches_of_branches _ _ _ _ _ _ _ e
  apply (branches_iff _ _ _ _ [] 0).mpr
  intro t f ef r read
  rw [Nat.zero_add]
  have eq : s.layout.bits (i.replace q (i.label q')) t r = s.layout.bits q t r := by
    apply s.layout.bits_replace
    intro k hr ht
    subst t r
    have v := (s.exact_source i k q w e f).mpr ⟨ef,read⟩
    have v' := (s.exact_source i k q' w e' f).mpr ⟨ef,read⟩
    exact Bool.eq_iff_iff.mpr ((s.exact_class i k q' w e' f v').trans
      (s.exact_class i k q w e f v).symm)
  rw [eq]
  have h := (branches_iff _ _ _ _ [] 0).mp (s.branches_valid q w e) t f ef r read
  rw [Nat.zero_add] at h
  exact h

end ThinMatmul.ReaderPolicy.Setup
