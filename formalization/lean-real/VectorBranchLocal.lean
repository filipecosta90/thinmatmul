import VectorBranch

/-!
# Integral coefficients at the two binary reader maps

A forward column is a difference of two monomials or a quotient
lift. A backwards column adds at most p+1 impulses to the final
row. This gives a uniform height bound before clearing denominators.
-/
namespace ThinMatmul.IntegralAlgebra.VectorBranch
open PolynomialSplit BinarySplit
open SmoothOrders (orders)
open Interpolate (unitPoly Local)
open BatchRestriction (Cell impulse)
noncomputable section
variable {m n p a b c r u v : ℕ} {hm : 0 < m}

def Bound (k : ℕ) (x : K hm) :=
  ∃ z : E m, (extension hm).h.map z = x ∧ Height (orders m) z k

namespace Bound
variable {x y : K hm}

theorem zero (n : ℕ) : Bound n (0 : K hm) :=
  ⟨0,(extension hm).h.zero,Height.zero _ _⟩

theorem one : Bound 1 (1 : K hm) :=
  ⟨1,(extension hm).h.one,(IntegralAlgebra.one _).height⟩

theorem weaken (h : Bound u x) (le : u ≤ v) : Bound v x := by
  obtain ⟨z,hz,w⟩ := h
  exact ⟨z,hz,w.weaken le⟩

theorem add (h : Bound u x) (k : Bound v y) : Bound (u+v) (x+y) := by
  obtain ⟨z,hz,w⟩ := h
  obtain ⟨t,ht,f⟩ := k
  exact ⟨z+t,by rw [(extension hm).h.add,hz,ht],w.add f⟩

theorem neg (h : Bound u x) : Bound u (-x) := by
  obtain ⟨z,hz,w⟩ := h
  refine ⟨-z,?_,?_⟩
  · have e := (extension hm).h.add (-z) z
    rw [Lean.Grind.Ring.neg_add_cancel,(extension hm).h.zero,hz] at e
    grind
  · intro i
    refine Nat.le_trans (Nat.le_of_eq ((congrArg Int.natAbs (coord_neg (A (orders m)).D i z)).trans (Int.natAbs_neg _))) ?_
    exact w i

theorem sub (h : Bound u x) (k : Bound v y) : Bound (u+v) (x-y) := by
  rw [Lean.Grind.Ring.sub_eq_add_neg]
  exact h.add k.neg

theorem unit (i j : ℕ) : Bound 1 (unitPoly (K:=K hm) i j) := by
  unfold unitPoly
  split
  · exact one
  · exact zero _

theorem shifted {f : Poly (K hm)} (h : ∀ i, Bound u (f i)) (r i : ℕ) :
    Bound u (shift r f i) := by
  unfold shift
  split
  · exact h _
  · exact zero _

theorem merged (q : Poly (K hm)) (h : ∀ i, Bound 1 (q i)) (r n : ℕ)
    (j : Fin (n+1)) (i : ℕ) : Bound 1 (merge r n q 0 j i) := by
  induction n generalizing q with
  | zero =>
    have e : j = 0 := by omega
    rw [e]
    exact h i
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [merge,cons_zero,zero_at,shift_zero]
      change Bound 1 (low r q i - 0)
      rw [Lean.Grind.Ring.sub_eq_add_neg,Lean.Grind.AddCommGroup.neg_zero,
          Lean.Grind.Semiring.add_zero]
      unfold low
      split
      · exact h _
      · exact zero _
    | succ j =>
      rw [merge,cons_succ,add_at,add_at]
      have e : first n (0 : Poly (K hm)) j i = 0 := by cases j using Fin.cases <;> rfl
      change Bound 1 (first n (0 : Poly (K hm)) j i + merge r n (drop r q) 0 j i)
      rw [e,Lean.Grind.Semiring.add_comm,Lean.Grind.Semiring.add_zero]
      exact ih (drop r q) (fun _ => h _) j

theorem input (l : Fin 4) (x : Local (p+2)) (i : Cell p (b+r)) :
    Bound 2 (inputMap (K:=K hm) a b c r l x i) := by
  unfold inputMap source
  split
  · have h (j : Fin (p+2)) (k : ℕ) : Bound 1 (single (K:=K hm) x j k) := by
      unfold single
      split
      · exact unit ..
      · exact zero _
    exact (h _ _).sub (shifted (h _) _ _)
  · refine (merged _ ?_ r p i.1 i.2.val).weaken (by decide)
    intro k
    unfold pack
    split
    · exact zero _
    split
    · exact unit ..
    · exact zero _

theorem combined {g : Rows (K hm) (n+1)}
    (h : ∀ j i, Bound 1 (g j i)) (r i : ℕ) :
    Bound (n+1) (combine r n g i) := by
  induction n generalizing i with
  | zero => exact h _ _
  | succ n ih =>
    refine ((h 0 i).add (shifted (fun k => ih (g:=tail g) (fun j => h j.succ) k) r i)).weaken ?_
    omega

theorem back {g : Rows (K hm) n} {z : Poly (K hm)}
    (h : ∀ j i, Bound 1 (g j i)) (q : ∀ i, Bound u (z i))
    (r : ℕ) (j : Fin (n+1)) (i : ℕ) : Bound (n+u) (backwards r n g z j i) := by
  induction n generalizing i with
  | zero =>
    rw [show j = 0 from by omega,Nat.zero_add]
    exact q i
  | succ n ih =>
    have child := ih (g:=tail g) (fun j => h j.succ)
    cases j using Fin.cases with
    | zero =>
      refine ((h 0 i).add (shifted (child 0) r i)).weaken ?_
      omega
    | succ j => exact (child j i).weaken (by omega)

theorem output (l : Fin 4) (x : Local (p+2)) (i : Cell p (b+r+a)) :
    Bound (2*(p+1)) (outputMap (K:=K hm) a b c r l x i) := by
  have z (j k) : Bound 1 (impulse (K:=K hm) i j k) := by
    unfold impulse
    split
    · exact one
    · exact zero _
  unfold outputMap readout
  split
  · exact (back z (fun k => (combined z r ((p+1)*r+k)).neg) r x.1 x.2).weaken (by omega)
  · unfold Q middle
    split
    · exact (combined z r _).weaken (by omega)
    · exact zero _

end Bound
end
end ThinMatmul.IntegralAlgebra.VectorBranch
