import ThinMatmul.BatchRestrictionLinear
import ThinMatmul.DenseNetwork

/-!
# A parent convolution and its two reader maps

Input and output coordinates carry both the old dot digit and a
coefficient of a polynomial. For a fixed input address and monomial
there is a unique contributing output address. This turns the
double coefficient sum into the shift used in the split.
-/

namespace ThinMatmul.BatchRestriction
open Lean.Grind ThinMatmul.PolynomialSplit ThinMatmul.Interpolate ThinMatmul.Panel
universe u
variable {K : Type u} [CommRing K] {p a b c r n : Nat} {I : Type}

theorem select [DecidableEq I] (l : List I) (nd : l.Nodup) (i : I) (hi : i ∈ l)
    (f : I → K) :
    total l (fun j => if i = j then f j else 0) = f i := by
  refine Eq.trans ?_ ((total_delta l nd i (f i)).trans (ite_eq_left hi))
  apply total_congr
  intro j _
  split <;> simp_all

theorem pull (l : List I) (z : K) (f : I → K) :
    total l (fun i => z * f i) = z * total l f :=
  (through_total l f (fun a => z*a) (Semiring.left_distrib z)).symm

abbrev Cell (p n : Nat) := Fin (p+1) × Fin n

def cells (p n : Nat) := (Schedule.fin (p+1)).pair (Schedule.fin n)

theorem cells_nd (p n : Nat) : (cells p n).entries.Nodup :=
  Dense.distinct_pair _ _ (List.nodup_finRange _) (List.nodup_finRange _)

def shifted (t : Fin (a+1)) (x : Cell p n) : Cell p (n+a) :=
  (x.1,⟨x.2.val+t.val,by have := x.2.isLt; omega⟩)

def coefficient (t : Fin (a+1)) (x : Cell p n) (y : Cell p (n+a)) : K :=
  if shifted t x = y then 1 else 0

def impulse (j : Cell p n) : Rows K (p+1) :=
  fun i k => if j.1 = i ∧ j.2.val = k then 1 else 0

theorem shifted_sum (t : Fin (a+1)) (X : Rows K (p+1)) (fit : Fits n X) :
    sumRows (cells p n).entries (fun j =>
      scaleRows (X j.1 j.2.val) (impulse (shifted t j))) = shiftRows t.val X := by
  funext i k
  change total (cells p n).entries (fun j => X j.1 j.2.val *
    (if j.1 = i ∧ j.2.val + t.val = k then 1 else 0)) = shift t.val (X i) k
  by_cases ok : t.val ≤ k ∧ k-t.val < n
  · let v : Cell p n := (i,⟨k-t.val,ok.2⟩)
    rw [shift,ite_eq_left ok.1]
    refine Eq.trans ?_ (select _ (cells_nd p n) v (Schedule.covers _ _)
      (fun j => X j.1 j.2.val))
    apply total_congr
    intro j _
    have e : j.1 = i ∧ j.2.val+t.val = k ↔ v = j := by
      simp only [v,Prod.ext_iff,Fin.ext_iff]
      omega
    simp only [e]
    split <;> simp [Semiring.mul_one,Semiring.mul_zero]
  · have e : shift t.val (X i) k = 0 := by
      unfold shift
      split
      · exact fit i _ (by omega)
      · rfl
    rw [e]
    refine Eq.trans ?_ (total_zero (cells p n).entries)
    apply total_congr
    intro j _
    have ne : j.2.val + t.val ≠ k := by have := j.2.isLt; omega
    simp [ne,Semiring.mul_zero]

end ThinMatmul.BatchRestriction
