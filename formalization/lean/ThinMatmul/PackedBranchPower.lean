import ThinMatmul.PackedBranchRoot
import ThinMatmul.PackedHistoryBinary

/-!
# The rank test for parallel copies over a commutative ring

A fixed ranked batch is a product of the parallel reader matrices.
If two readers choose unequal ranks, one factor has the forbidden
ordinary-to-exchange corner. That single zero suffices, even in a
ring with zero divisors and regardless of the proposed held word.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.PackedHistory (Batch Active Rank)
universe u
variable {K : Type u} [CommRing K] {u₀ m a b c r s : Nat}

def source (K : Type u) [CommRing K] (u₀ m a b r : Nat) : Nat → Tensor K
  | 0 => diag K [()]
  | s+1 => (root K u₀ m a b r).prod (source K u₀ m a b r s)

def branch (K : Type u) [CommRing K] (u₀ m a b c : Nat) :
    (s : Nat) → (Fin s → Bool) → Tensor K
  | 0,_ => diag K [()]
  | s+1,q => (leaf K u₀ m a b c (q 0)).prod (branch K u₀ m a b c s (fun i => q i.succ))

namespace Split
variable (S : Split K u₀ m a b c r)

def power : (s : Nat) → (q : Fin s → Bool) →
    Restriction (source K u₀ m a b r s) (branch K u₀ m a b c s q)
  | 0,_ => (MultiTensor.Rank.direct [()] (by simp)).formula
  | s+1,q => (S.restrict (q 0)).parallel (power s (fun i => q i.succ))

theorem blocked (i j k : Fin s → Bool) (bad : ∃ h, j h = false ∧ k h = true) :
    ∀ x ∈ (branch K u₀ m a b c s i).xs,
    ∀ y ∈ (branch K u₀ m a b c s j).ys,
    ∀ z ∈ (branch K u₀ m a b c s k).zs,
      (source K u₀ m a b r s).form ((S.power s i).maps.left x)
        ((S.power s j).maps.right y) ((S.power s k).maps.out z) = 0 := by
  induction s with
  | zero => obtain ⟨h,_⟩ := bad; exact Fin.elim0 h
  | succ s ih =>
    intro x hx y hy z hz
    let a' := S.power s (fun h => i h.succ)
    let b' := S.power s (fun h => j h.succ)
    let c' := S.power s (fun h => k h.succ)
    refine (Tensor.form_prod (root K u₀ m a b r) (source K u₀ m a b r s)
      ((S.restrict (i 0)).maps.left x.1) ((S.restrict (j 0)).maps.right y.1)
      ((S.restrict (k 0)).maps.out z.1) (a'.maps.left x.2) (b'.maps.right y.2)
      (c'.maps.out z.2)).trans ?_
    obtain ⟨h,hj,hk⟩ := bad
    cases h using Fin.cases with
    | zero =>
      have first (q g : Bool) (ej : q = false) (ek : g = true)
          (Y : (leaf K u₀ m a b c q).Y) (Z : (leaf K u₀ m a b c g).Z)
          (mem : Y ∈ (leaf K u₀ m a b c q).ys) :
          (root K u₀ m a b r).form ((S.restrict (i 0)).maps.left x.1)
            ((S.restrict q).maps.right Y) ((S.restrict g).maps.out Z) = 0 := by
        subst q; subst g
        exact S.vanish _ _ _ _ mem
      exact (congrArg (· * _) (first _ _ hj hk _ _ (member hy).1)).trans (Semiring.zero_mul _)
    | succ h =>
      have tail := ih (fun w => i w.succ) (fun w => j w.succ) (fun w => k w.succ)
        ⟨h,hj,hk⟩ x.2 (member hx).2 y.2 (member hy).2 z.2 (member hz).2
      exact (congrArg (_ * ·) tail).trans (Semiring.mul_zero _)

variable {R : Type} [DecidableEq R] {w : Batch}

def bits (A : Active R w) (h : Rank w) := fun i => decide (A.labels h i = 3)

theorem mismatch (A : Active R w) (j k : Rank w) (ne : j ≠ k) :
    ∃ h, bits A j h = false ∧ bits A k h = true := by
  apply Classical.byContradiction
  intro no
  apply ne
  apply A.labels_order
  intro h
  by_cases e : A.labels k h ≤ A.labels j h
  · exact e
  · have hj := A.labels_binary j h
    have hk := A.labels_binary k h
    exact (no ⟨h,by simp [bits]; omega,by simp [bits]; omega⟩).elim

def forks (A : Active R w) :
    PackedRestriction.Siblings (source K u₀ m a b r w.s)
      (fun i => branch K u₀ m a b c w.s (bits A i)) where
  step h := S.power _ (bits A h)
  zero i j k ne := S.blocked (bits A i) _ _ (mismatch A j k ne)

end Split
end ThinMatmul.PackedBranch.Parallel
