import ThinMatmul.BinaryLaws
import ThinMatmul.BatchCanonicalRestriction

/-!
# A single agreement test for the binary split

The two readers select codewords in one permutation class. A
nonzero product forces the first codeword to dominate the second
coordinate by coordinate. Their equal weights then force equality.
-/
namespace ThinMatmul.BinaryBatch
open Lean.Grind ThinMatmul.Panel ThinMatmul.Interpolate ThinMatmul.BatchRestriction
open ThinMatmul.DisjointRecovery
universe u
variable {K : Type u} [Field K] {a b c d m n p r s : Nat} {w : Labels s}
    (A : Laws K p a b c r) (S : Selection w d m)

def Binary (w : Labels s) := ∀ i, w i = 0 ∨ w i = 3

theorem code (hw : Binary w) (x : Digits d m) : Binary (S.code x) := by
  rw [S.labels]
  exact fun i => hw (S.order x i)

def parent (t : Digits s (a+1)) (X Y : Fin s → Local (p+2)) (x h k : Digits d m) :=
  prod (fun i => A.slice (t (S.order x i)).val (X (S.order h i))
    (Y (S.order k i)) (S.code h i) (S.code k i))

variable (hw : Binary w) (t : Digits s (a+1)) (X Y : Fin s → Local (p+2))
    (hx : Shape w (sourceLength a b c) X) (hy : Shape w (targetLength a b c) Y)

include hw hx

theorem agree (x h k : Digits d m) (live : parent A S t X Y x h k ≠ 0) : h = k := by
  have e : ∀ i, S.code k i ≤ S.code h i := by
    intro i
    apply Nat.le_of_not_gt
    intro lt
    exact prod_ne _ live i (A.lower (Nat.le_of_lt_succ (t (S.order x i)).isLt) _ _ _ _
      (by rw [S.labels]; exact (hx _).1) (code S hw h i) (code S hw k i) lt)
  exact S.inj ((ordered _ _ e).2 (weight_eq _ _ ((S.typed h).trans (S.typed k).symm)))

include hy

theorem match_parent (x : Digits d m) :
    parent A S t X Y x x x = children w t X Y := by
  refine Eq.trans ?_ (prod_reorder (S.order x) (S.perm x)
    (fun i => child (t i).val (X i) (Y i) (w i)))
  apply congrArg prod
  funext i
  simp only [S.labels,Function.comp_apply]
  exact A.diagonal (Nat.le_of_lt_succ (t _).isLt) _ _ _ (hx _).1 (hy _).1 (hw _)

theorem restrict_words (q : Fin (m+n-1) → K) (distinct : Function.Injective q)
    (x h k : Digits d m) (y u : Digits d n) :
    total (evaluations d m n) (fun e => held q e x * first q e h y *
      second q e k u * parent A S t X Y x h k) =
      if x = h ∧ h = k ∧ y = u then children w t X Y else 0 := by
  by_cases e : h = k
  · subst k
    rw [← through_total _ _ (fun z => z * parent A S t X Y x h h)
      (fun a b => Semiring.right_distrib a b _),diagonal q distinct]
    by_cases hit : x = h ∧ y = u
    · simp [hit.1,hit.2,Semiring.one_mul,match_parent A S hw t X Y hx hy]
    · simp [hit,Semiring.zero_mul]
  · have zero : parent A S t X Y x h k = 0 :=
      Classical.byContradiction fun ne => e (agree A S hw t X Y hx x h k ne)
    simp [zero,e,Semiring.mul_zero,total_zero]

def input (h : Digits d m) (X : Fin s → Local (p+2)) (u : Word s (Cell p (b+r))) :=
  prod (fun i => A.inputMap (S.code h i) (X (S.order h i)) (u i))

def output (k : Digits d m) (Y : Fin s → Local (p+2)) (v : Word s (Cell p (b+r+a))) :=
  prod (fun i => A.outputMap (S.code k i) (Y (S.order k i)) (v i))

theorem word_slice (x h k : Digits d m) :
    total (indices (cells p (b+r)) s) (fun u =>
      total (indices (cells p (b+r+a)) s) (fun v =>
        base (leftWord S x t) u v * (input A S h X u * output A S k Y v))) =
      parent A S t X Y x h k := by
  let f := fun (i : Fin s) y z => coefficient (t (S.order x i)) y z *
    (A.inputMap (S.code h i) (X (S.order h i)) y *
      A.outputMap (S.code k i) (Y (S.order k i)) z)
  simp only [base,leftWord,input,output,prod_mul]
  refine Eq.trans (double_factor _ _ f) ?_
  apply congrArg prod
  funext i
  exact A.factor _ _ _ _ _ (by rw [S.labels]; exact (hx _).1)
    (by rw [S.labels]; exact (hy _).1) (code S hw h i) (code S hw k i)

end ThinMatmul.BinaryBatch
