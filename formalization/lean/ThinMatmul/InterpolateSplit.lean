import ThinMatmul.InterpolateRestriction
import ThinMatmul.PolynomialSplit

/-!
# Reader entries of the polynomial split

The number of dot positions before splitting is p+1. Label zero
returns p positions. The other labels return one position each, so
the first coordinate of a local address is ignored on those labels.
The held monomial has degree t at most a.
-/

namespace ThinMatmul.Interpolate
open Lean.Grind ThinMatmul.PolynomialSplit
universe u
variable {K : Type u} [CommRing K] {p a b c r t : Nat}

abbrev Local (p : Nat) := Fin p × Nat

def sourceLength (a b c : Nat) (l : Fin 4) := if l = 3 then c+a else b
def targetLength (a b c : Nat) (l : Fin 4) := if l = 3 then c else b+a

def unitPoly (j : Nat) : Poly K := fun k => if k = j then 1 else 0

theorem short_unit {i : Nat} (hi : i < b) : Short b (unitPoly (K := K) i) := by
  intro k hk
  simp [unitPoly,show k ≠ i by omega]

def source (l : Fin 4) (x : Local p) : Blocks K p :=
  let e : Poly K := unitPoly x.2
  { pairs := fun i => if l = 0 ∧ i = x.1 then e else 0
    x := if l = 1 then e else 0
    y := if l = 2 then e else 0
    z := if l = 3 then e else 0 }

def read (l : Fin 4) (y : Local p) (v : Blocks K p) :=
  if l = 0 then v.pairs y.1 y.2 else if l = 1 then v.x y.2
  else if l = 2 then v.y y.2 else v.z y.2

theorem four_cases (l : Fin 4) : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega

theorem source_valid (l : Fin 4) (x : Local p) (hx : x.2 < sourceLength a b c l) :
    Valid b (c+a) (source (K := K) l x) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    unfold source
    dsimp only
    split
    · next h => exact short_unit (by simpa [sourceLength,h.1] using hx)
    · exact short_zero _
  all_goals
    simp only [source]
    split
    · next h => exact short_unit (by simpa [sourceLength,h] using hx)
    · exact short_zero _

def slice (a b c r t : Nat) (x y : Local p) (l j : Fin 4) : K :=
  read j y (PolynomialSplit.decode r (b+a) c
    (shiftRows t (encode r b (c+a) (source l x))))

theorem pack_zero (b c : Nat) : pack b c (0 : Poly K) 0 0 = 0 := by
  funext i
  simp [pack]

theorem slice_zero (size : (p+1)*r = b+c+a) (ht : t ≤ a)
    (x y : Local p) (l j : Fin 4) (hx : x.2 < sourceLength a b c l) (lt : l < j) :
    slice a b c r t x y l j = (0 : K) := by
  rw [slice,(four_diagonal_blocks size).2.2 t ht _ (source_valid l x hx)]
  rcases four_cases l with rfl|rfl|rfl|rfl <;>
    rcases four_cases j with rfl|rfl|rfl|rfl <;>
    first | (exfalso; omega) |
      simp [source,read,pack_zero,transpose,left,right,Semiring.add_zero]

def child (t : Nat) (x y : Local p) (l : Fin 4) : K :=
  if (l = 0 → x.1 = y.1) ∧ (if l = 3 then x.2 = t+y.2 else y.2 = x.2+t)
  then 1 else 0

theorem shift_unit (x y t : Nat) :
    shift t (unitPoly (K := K) x) y = if y = x+t then 1 else 0 := by
  unfold shift unitPoly
  split <;> split <;> (try split) <;> first | rfl | (exfalso; omega)

theorem slice_diagonal (size : (p+1)*r = b+c+a) (ht : t ≤ a)
    (x y : Local p) (l : Fin 4) (hx : x.2 < sourceLength a b c l)
    (hy : y.2 < targetLength a b c l) :
    slice a b c r t x y l l = child (K := K) t x y l := by
  rw [slice,(four_diagonal_blocks size).2.2 t ht _ (source_valid l x hx)]
  rcases four_cases l with rfl|rfl|rfl|rfl
  · by_cases eq : x.1 = y.1
    · simp [source,read,pack_zero,kernel_shift,coords_merge,shiftRows,eq,child,
        shift_unit,Semiring.add_zero]
    · simp [source,read,pack_zero,kernel_shift,coords_merge,shiftRows,eq,Ne.symm eq,
        child,Semiring.add_zero]
  · simp [source,read,pack_zero,left,child,shift_unit,Semiring.add_zero]
  · simp [source,read,pack_zero,right,child,shift_unit,Semiring.add_zero]
  · have cap : y.2 < c := by simpa [targetLength] using hy
    simp [source,read,child,transpose,low,drop,unitPoly,cap,eq_comm]

end ThinMatmul.Interpolate
