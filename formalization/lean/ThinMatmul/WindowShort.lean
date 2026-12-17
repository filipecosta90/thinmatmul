import ThinMatmul.WindowTests

/-!
# Short expansion for a concrete graded program

The stored values are entries of the tensor powers of prefixes of
the very same sparse program. The lemma counts list terms, with
multiplicities, before cancellations.
-/
namespace ThinMatmul.WindowPower
open Lean.Grind Std ThinMatmul.Layer ThinMatmul.GradedExpansion ThinMatmul.WeightedScan
open ThinMatmul.ScanCost (cutoff)
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {S : Type} {P : Nat}
    {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] {n d : Nat}
    (l : List (Step K S P)) (bs : List (Band S A)) (all : Schedule S)
    (t : Nat) (γ : A)

theorem prefix_eq (j : Nat) (fit : j ≤ l.length) :
    series (base l) j = Layer.run (l.take j) := by
  have general (x : S → K) (k : Nat) : series (base l) k x = (base l).eval x k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [series,Function.comp_apply,ih]; rfl
  exact funext fun x => (general x j).trans (eval_prefix _ _ _ _ fit)

def cache (x : Tuple S t → K) (j : Nat) := power (Layer.run (l.take j)) t x

include all in
theorem short (hn : 0 < n) (pos : 0 < γ) (gap : γ*(n:A)*(n:A) = (d:A))
    (h : Covered l bs) (last : ∀ b ∈ bs, b.hi ≤ l.length)
    (s : Tuple S t) :
    let p := checked l bs t γ n
    (p.expand l.length s).length ≤
      2^t * (2*(l.length*P)+1)^(t+cutoff (6*t*d*budget bs) n) ∧
    (∀ z ∈ p.expand l.length s, z.depth = 0 ∨ p.stored z.depth z.slot) ∧
    ∀ (x : Tuple S t → K) (y : K),
      Plan.sumOn (p.expand l.length s)
        (fun z => cache l t x z.depth z.slot * (z.coeff * y)) =
          power (Layer.run l) t x s * y := by
  have out := (checked l bs t γ n).short_products pos hn gap (tests l bs all t γ hn h)
    (tracks l bs all t γ hn h pos) l.length s
  rw [budget_eq] at out
  refine ⟨out.1,out.2.1,fun x y => ?_⟩
  have correct (j : Nat) (r : Tuple S t) (hj : j = 0 ∨ (checked l bs t γ n).stored j r) :
      cache l t x j r = (checked l bs t γ n).eval x j r := by
    have fit : j ≤ l.length := by
      rcases hj with rfl | hs
      · exact Nat.zero_le _
      · obtain ⟨b,hb,hit⟩ := List.any_eq_true.mp hs
        exact Nat.le_trans (_root_.of_decide_eq_true (Bool.and_eq_true_iff.mp hit).1).2 (last b hb)
    rw [checked,plan_eval _ all,prefix_eq _ j fit]
    rfl
  exact (out.2.2 x _ correct y).trans (congrArg (fun z => z s * y) (eval l all t _ x))

end ThinMatmul.WindowPower
