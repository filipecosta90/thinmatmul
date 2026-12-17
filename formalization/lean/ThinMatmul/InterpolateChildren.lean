import ThinMatmul.BinaryRefinement
import ThinMatmul.InterpolateOrder
import ThinMatmul.InterpolateSplit

/-!
# Polynomial factors in a single batch

Each leg permutes the s factors using only its own proposed word.
The held leg uses the code of x. The input reader uses h,y and the
output reader uses k,u. On surviving terms these three permutations
agree. The result is the same ordered product of child slices in all
m^d copies, tensored with a reader dot of size n^d.
-/

namespace ThinMatmul.Interpolate
open Lean.Grind ThinMatmul.Panel ThinMatmul.PackedDigit
universe u
variable {K : Type u} [Field K] {p a b c r s d m n : Nat} {w : Labels s}

def Shape (w : Labels s) (bound : Fin 4 → Nat) (X : Fin s → Local p) :=
  ∀ i, (X i).2 < bound (w i) ∧ (w i ≠ 0 → (X i).1.val = 0)

def children {K : Type u} [CommRing K] (w : Labels s) (t : Fin s → Fin (a+1)) (X Y : Fin s → Local p) : K :=
  prod (fun i => child (t i).val (X i) (Y i) (w i))

namespace Selection
variable (S : Selection w d m)

def entries (b c r : Nat) (t : Fin s → Fin (a+1)) (X Y : Fin s → Local p)
    (x h k : Digits d m) (i : Fin s) (l j : Fin 4) : K :=
  if l = S.code h i then
    BinarySplit.Refinement.matrix a b c r (t (S.order x i)).val (X (S.order h i)) (Y (S.order k i)) l j
  else 0

theorem lower (size : (p+1)*r = b+c+a)
    (t : Fin s → Fin (a+1)) (X Y : Fin s → Local p)
    (hx : Shape w (sourceLength a b c) X) (x h k : Digits d m) :
    Triangular (S.entries (K := K) b c r t X Y x h k) := by
  intro i l j lt
  unfold entries
  split
  · next e =>
    apply BinarySplit.Refinement.triangular size (Nat.le_of_lt_succ (t _).isLt) _ _ _ _ _ lt
    rw [e,S.labels]
    exact (hx _).1
  · rfl

theorem matching (size : (p+1)*r = b+c+a)
    (t : Fin s → Fin (a+1)) (X Y : Fin s → Local p)
    (hx : Shape w (sourceLength a b c) X) (hy : Shape w (targetLength a b c) Y)
    (x : Digits d m) :
    block (S.entries b c r t X Y x x x) (S.code x) (S.code x) =
      children (K := K) w t X Y := by
  refine Eq.trans ?_ (prod_reorder (S.order x) (S.perm x)
    (fun i => child (t i).val (X i) (Y i) (w i)))
  apply congrArg prod
  funext i
  simp only [entries,ite_true,S.labels,Function.comp_apply]
  exact BinarySplit.Refinement.same size (Nat.le_of_lt_succ (t _).isLt) _ _ _ (hx _).1 (hy _).1

def parent (b c r : Nat) (t : Fin s → Fin (a+1)) (X Y : Fin s → Local p)
    (x h k : Digits d m) : K :=
  prod (fun i => BinarySplit.Refinement.matrix a b c r (t (S.order x i)).val (X (S.order h i))
    (Y (S.order k i)) (S.code h i) (S.code k i))

theorem parent_eq (b c r : Nat) (t : Fin s → Fin (a+1)) (X Y : Fin s → Local p)
    (x h k : Digits d m) :
    S.parent (K := K) b c r t X Y x h k =
    block (S.entries b c r t X Y x h k) (S.code h) (S.code k) := by
  simp [parent,block,entries]

theorem restricted (size : (p+1)*r = b+c+a)
    (q : Fin (m+n-1) → K) (distinct : Function.Injective q)
    (t : Fin s → Fin (a+1)) (X Y : Fin s → Local p)
    (hx : Shape w (sourceLength a b c) X) (hy : Shape w (targetLength a b c) Y)
    (x h k : Digits d m) (y u : Digits d n) :
    total (evaluations d m n) (fun z =>
      held q z x * first q z h y * second q z k u * S.parent b c r t X Y x h k) =
    if x = h ∧ h = k ∧ y = u then children w t X Y else 0 := by
  simp only [S.parent_eq]
  rw [restriction q distinct _ (S.lower size t X Y hx x h k) w _ S.inj S.typed]
  split
  · next e =>
    obtain ⟨rfl,rfl,_⟩ := e
    exact S.matching size t X Y hx hy _
  · rfl

end Selection

theorem one_batch (size : (p+1)*r = b+c+a)
    (q : Fin (m+n-1) → K) (distinct : Function.Injective q)
    (w : Labels s) (room : m^d ≤ (typeWords w).length) :
    ∃ S : Selection w d m,
      (evaluations d m n).length = (Square.schedule d (max m n)).length * (m+n-1)^d ∧
      (Square.schedule d (max m n)).length ≤ (8*d*(max m n)^2+1)^3 ∧
      ∀ (t : Fin s → Fin (a+1)) (X Y : Fin s → Local p),
        Shape w (sourceLength a b c) X → Shape w (targetLength a b c) Y →
      ∀ (x h k : Digits d m) (y u : Digits d n),
        total (evaluations d m n) (fun z =>
          held q z x * first q z h y * second q z k u * S.parent b c r t X Y x h k) =
        if x = h ∧ h = k ∧ y = u then children w t X Y else 0 := by
  obtain ⟨S⟩ := select w room
  exact ⟨S,evaluations_size ..,(Square.square_test ..).1,S.restricted size q distinct⟩

end ThinMatmul.Interpolate
