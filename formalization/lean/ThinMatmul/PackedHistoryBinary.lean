import ThinMatmul.PackedHistorySeparation
import ThinMatmul.BinaryFinite
import ThinMatmul.BinarySlots

/-!
Connection to the binary split. The label multiplicities have exactly
the rank count. At unequal reader ranks the product of local slices
vanishes. At equal reader ranks it is the product of the children.
-/
namespace ThinMatmul.PackedHistory
open Lean.Grind ThinMatmul.Population ThinMatmul.Interpolate
universe u

theorem bin_zero {k n : Nat} (h : n < k) : bin n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> first | rfl | omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [bin, ih (k := k) (by omega), ih (by omega)]

theorem bin_full (n : Nat) : bin n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bin, ih, bin_zero (by omega)]

theorem bin_factorial {k n : Nat} (hk : k ≤ n) :
    bin n k * (fact (n-k) * fact k) = fact n := by
  induction n generalizing k with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; rfl
  | succ n ih =>
    cases k with
    | zero => simp [bin, fact]
    | succ k =>
      by_cases he : k = n
      · subst k; rw [bin_full, Nat.sub_self, fact, Nat.one_mul, Nat.one_mul]
      have a := ih (k := k) (by omega)
      have c := ih (k := k+1) (by omega)
      have e : fact (n-k) = (n-k) * fact (n-(k+1)) := by
        rw [show n-k = n-(k+1)+1 by omega, fact]
      rw [bin, Nat.add_mul, Nat.succ_sub_succ]
      calc
        _ = (k+1) * (bin n k * (fact (n-k) * fact k)) +
            (n-k) * (bin n (k+1) * (fact (n-(k+1)) * fact (k+1))) := by
          congr 1
          · rw [fact]; ac_rfl
          · rw [e]; ac_rfl
        _ = _ := by rw [a, c, ← Nat.add_mul, show k+1+(n-k) = n+1 by omega, fact]

theorem Batch.type_class (w : Batch) :
    ∃ u : Labels w.s, BinaryBatch.Binary u ∧ (List.ofFn u).count 0 = w.s-w.k ∧
      (List.ofFn u).count 3 = w.k ∧ (typeWords u).length = w.M := by
  obtain ⟨u,h,e,f,c⟩ := BinaryBatch.prototype w.fit
  exact ⟨u,h,e,f,Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos _) (fact_pos _))
    (c.trans (bin_factorial w.fit).symm)⟩

namespace Active
variable {R : Type} [DecidableEq R] {w : Batch} (A : Active R w)

def root (i : Fin w.s) := A.roots[i.val]'(by rw [A.size]; exact i.isLt)

def labels (h : Rank w) (i : Fin w.s) : Fin 4 :=
  if A.root i ∈ A.exchange h then 3 else 0

theorem labels_binary (h : Rank w) : BinaryBatch.Binary (A.labels h) := by
  intro i
  unfold labels
  split <;> simp

theorem labels_order {h g : Rank w} (le : ∀ i, A.labels g i ≤ A.labels h i) : h = g := by
  apply A.agree
  intro a ha
  obtain ⟨j, hj⟩ := List.get_of_mem ((A.legal g).1.subset ha)
  let i : Fin w.s := ⟨j, by rw [← A.size]; exact j.isLt⟩
  have hr : A.root i = a := hj
  by_cases e : a ∈ A.exchange h
  · exact e
  · have ht := le i
    simp only [labels, hr, ha, e, ↓reduceIte] at ht
    omega

variable {K : Type u} [CommRing K] {p a b c r : Nat}

def slices (L : BinaryBatch.Laws K p a b c r) (t : Fin w.s → Fin (a+1))
    (X Y : Fin w.s → Local (p+2)) (h g : Rank w) :=
  prod (fun i => L.slice (t i).val (X i) (Y i) (A.labels h i) (A.labels g i))

theorem binary_block (L : BinaryBatch.Laws K p a b c r) (t : Fin w.s → Fin (a+1))
    (X Y : Fin w.s → Local (p+2)) (h g : Rank w)
    (hx : ∀ i, (X i).2 < sourceLength a b c (A.labels h i))
    (hy : ∀ i, (Y i).2 < targetLength a b c (A.labels g i)) :
    A.slices L t X Y h g = if triangular (A.exchange h) (A.exchange g) then
      prod (fun i => child (t i).val (X i) (Y i) (A.labels h i)) else 0 := by
  split
  · rename_i e
    obtain rfl := (triangular_iff A h g).mp e
    exact congrArg prod (funext fun i => L.diagonal (Nat.le_of_lt_succ (t i).isLt)
      _ _ _ (hx i) (hy i) (A.labels_binary h i))
  · rename_i ne
    apply Classical.byContradiction
    intro hn
    apply ne
    apply (triangular_iff A h g).mpr
    apply A.labels_order
    intro i
    apply Nat.le_of_not_gt
    intro lt
    exact prod_ne _ hn i (L.lower (Nat.le_of_lt_succ (t i).isLt) _ _ _ _ (hx i)
      (A.labels_binary h i) (A.labels_binary g i) lt)

end Active
end ThinMatmul.PackedHistory
