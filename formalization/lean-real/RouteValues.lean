import RouteHeight

/-! Integral preimages of the coefficients of both directional maps
over the localized ring. Each component is bounded before clearing
the localization. -/
namespace ThinMatmul.IntegralAlgebra.VectorBranch.Routed
open ReaderSwap ReaderResidue PolynomialSplit
noncomputable section
variable {m n d h a b t : ℕ} {s : Bool} {hm : 0 < m}

theorem sumBound {I : Type} (l : List I) (f : I → K hm) (hf : ∀ i, Bound a (f i)) :
    Bound (l.length*a) (Panel.total l f) := by
  induction l with
  | nil => exact Bound.zero _
  | cons i l ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (hf i).add ih

theorem readH {u v : ℕ} {f : Grid u v → K hm} (hf : ∀ i, Bound a (f i)) (i j : ℕ) :
    Bound a (ReaderSwap.read f i j) := by
  unfold ReaderSwap.read
  split
  · split
    · exact hf _
    exact Bound.zero _
  exact Bound.zero _

theorem coeffH {f : QuotientRows (K hm) s n} (hf : ∀ i, Bound a (f i)) (j : Grid (a1 s n) (n+1)) :
    Bound ((n+1)*a) (coeff f j) := by
  cases s with
  | false => exact (hf j).weaken (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  | true =>
    have fw (i k : ℕ) : Bound (i*a) (forward f i k) := by
      induction i generalizing k with
      | zero => exact Bound.zero _
      | succ i ih =>
        rw [forward,Nat.succ_mul,Nat.add_comm]
        exact (readH hf _ _).add (ih _)
    have bw (i k : ℕ) : Bound (i*a) (backward f i k) := by
      induction i generalizing k with
      | zero => exact Bound.zero _
      | succ i ih =>
        rw [backward,Nat.succ_mul]
        exact Bound.sub (ih _) (readH hf _ _)
    change Bound _ (solve f j.1.val j.2.val)
    unfold solve
    split
    · exact (fw _ _).weaken (Nat.mul_le_mul_right _ (by omega))
    exact (bw _ _).weaken (Nat.mul_le_mul_right _ j.2.isLt.le)

theorem dirs {x : Exchange (K hm) s n} (hx : ∀ i, Bound a (x i)) (z : Copy s n) (k : Fin (n+1)) :
    Bound (a+a) (directions x z k) := by
  apply Bound.sub
  all_goals split
  all_goals first | exact readH hx _ _ | exact Bound.zero _

theorem quot {x : ReaderSwap.Array (K hm) s n} (hx : ∀ i k, Bound a (x i k))
    (z : Grid (n+1) (a1 s n)) : Bound (p s n*a) (quotient x z) := by
  unfold quotient
  apply Bound.weaken (sumBound _ _ (a:=a) ?_) (by rw [List.length_finRange])
  intro j
  unfold shifted
  split
  · split
    · exact hx _ _
    exact Bound.zero _
  exact Bound.zero _

theorem shiftH {x : Poly (K hm)} (hx : ∀ i, Bound a (x i)) (k j : ℕ) : Bound a (shift k x j) := by
  unfold shift
  split
  · exact hx _
  exact Bound.zero _

theorem back {f : Rows (K hm) t} {e : Poly (K hm)} (hf : ∀ j k, Bound a (f j k))
    (he : ∀ k, Bound b (e k)) (j : Fin (t+1)) (k : ℕ) :
    Bound (t*a+b) (BinarySplit.backwards 1 t f e j k) := by
  induction t generalizing k with
  | zero =>
    rw [show j = 0 by omega,Nat.zero_mul,Nat.zero_add]
    exact he _
  | succ t ih =>
    rw [Nat.succ_mul]
    cases j using Fin.cases with
    | zero =>
      rw [show t*a+a+b = a+(t*a+b) by omega]
      exact (hf 0 k).add (shiftH (fun v => ih (f:=tail f) (fun j => hf _) 0 v) 1 k)
    | succ j =>
      exact (ih (f:=tail f) (fun j => hf _) j k).weaken (by omega)

def repair (s : Bool) (n a : ℕ) := a+((n+1)*(p s n*a)+(n+1)*(p s n*a))

theorem undoH {x : ReaderSwap.Array (K hm) s n} (hx : ∀ i k, Bound a (x i k))
    (i : Fin (n+1)) (j : Fin (p s n+1)) (k : ℕ) :
    Bound (p s n*repair s n a+p s n*repair s n a) (decode x i j k) := by
  have hr (z u) : Bound (repair s n a) (restore x z u) :=
    Bound.sub (hx _ _) (dirs (coeffH (quot hx)) _ _)
  have rowH (z u) : Bound (repair s n a) (ReaderSwap.row (restore x) i z u) := by
    unfold ReaderSwap.row
    split
    · exact hr _ _
    exact Bound.zero _
  apply back rowH
  intro v
  have t := sumBound (List.finRange (p s n))
    (fun j => shift j.val (ReaderSwap.row (restore x) i j) (p s n+v))
    (fun j => shiftH (rowH j) _ _)
  rw [List.length_finRange] at t
  exact t.neg

end
end ThinMatmul.IntegralAlgebra.VectorBranch.Routed
