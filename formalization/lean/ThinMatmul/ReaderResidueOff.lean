import ThinMatmul.ReaderResidueTranspose
import ThinMatmul.ReaderResidueReturn

/-!
# The actual off-diagonal block on either move

For the first move read the unit pivots of the ordinary synthesis.
For the second, act on the exchanged output functional by the
inverse transpose, evaluated at an ordinary basis vector. All
coordinates here have a fixed fine residue and repetition.
-/

namespace ThinMatmul.ReaderResidue
open Lean.Grind ThinMatmul.ReaderSwap
open ThinMatmul.SpareCopies (Linear plus scale)
open ThinMatmul.Copies (combine)
universe u
variable {K : Type u} [CommRing K] {n : Nat}

abbrev Local (s branch : Bool) (n : Nat) := Grid (width s branch n) (n+1)

def ordinaryInput (x : Local false false n → K) : OrdIn K false n :=
  ⟨fun i j k => if h : k < n then x (combine j ⟨k,h⟩,i) else 0,by
    intro i j k hk
    simp [Nat.not_lt.mpr hk]⟩

def lowerOff (hn : 0 < n) (x : Local false false n → K) : Local false true n → K :=
  atPivot hn (synthesis (ordinaryInput x).val)

theorem lowerOff_spec (hn : 0 < n) (x : Local false false n → K)
    (g : QuotientRows K false n) (z : Local false true n) :
    (lower hn (ordinaryInput x,g)).2 z = lowerOff hn x z + coeff g z := rfl

theorem lowerOff_linear (hn : 0 < n) :
    Linear (lowerOff (K := K) hn) := by
  constructor
  · intro x y
    funext z
    simp only [lowerOff,atPivot,synthesis,BinarySplit.U,ordinaryInput,PolynomialSplit.shift,
      PolynomialSplit.sub_at,plus]
    grind
  · intro c x
    funext z
    simp only [lowerOff,atPivot,synthesis,BinarySplit.U,ordinaryInput,PolynomialSplit.shift,
      PolynomialSplit.sub_at,scale]
    grind

def ordinaryUnit (K : Type u) [CommRing K] (hn : 0 < n) (z : Local true false n) :
    Parent K true hn :=
  (⟨fun q k => if q = ordinary hn z.1 ∧ k = z.2 then 1 else 0,by
    intro j
    have neq : pivot (second := true) hn j.1 ≠ ordinary hn z.1 :=
      Ne.symm (ordinary_ne_pivot hn _ _)
    simp [atPivot,neq]⟩,fun _ => 0)

theorem ordinaryUnit_entry (K : Type u) [CommRing K] (hn : 0 < n)
    (z i : Local true false n) :
    entry hn (ordinaryUnit K hn z) i.2 ⟨false,i.1⟩ =
      if i = z then 1 else 0 := by
  have eq : ordinary hn (second := true) i.1 = ordinary hn z.1 ↔ i.1 = z.1 :=
    ⟨ordinary_inj hn,fun e => congrArg _ e⟩
  simp only [entry,ordinaryUnit,eq]
  simp only [Prod.ext_iff]

/-- The exchange index in the input vector uses the reversed degree
    and the opposite axis order from the increasing-order quotient. -/
def exchangeFunctional (x : Local true true n → K) (y : QuotientRows K true n) : K :=
  Panel.total (List.finRange (a1 true n)) fun i =>
    Panel.total (List.finRange (n+1)) fun k => x (i,k)*y (k,i.rev)

def upperOff (hn : 0 < n) (x : Local true true n → K) (z : Local true false n) : K :=
  ReaderSwap.inverseTranspose hn (fun t => exchangeFunctional x t.2) (ordinaryUnit K hn z)

theorem upperOff_spec (hn : 0 < n) (x : Local true true n → K) (z : Local true false n)
    (f : OrdIn K true n → K) :
    ReaderSwap.inverseTranspose hn (fun t => f t.1 + exchangeFunctional x t.2)
      (ordinaryUnit K hn z) =
      f (firstInv hn (ordinaryUnit K hn z).1) + upperOff hn x z := rfl

theorem functional_linear (y : QuotientRows K true n) :
    (∀ x z, exchangeFunctional (plus x z) y = exchangeFunctional x y + exchangeFunctional z y) ∧
    (∀ a x, exchangeFunctional (scale a x) y = a*exchangeFunctional x y) := by
  constructor
  · intro x z
    simp only [exchangeFunctional,plus,Semiring.right_distrib,Panel.total_add]
  · intro a x
    simp only [exchangeFunctional,scale,Semiring.mul_assoc]
    refine Eq.trans ?_ (Panel.through_total _ _ (fun b => a*b) (Semiring.left_distrib _)).symm
    apply Panel.total_congr
    intro i _
    exact (Panel.through_total _ _ (fun b => a*b) (Semiring.left_distrib _)).symm

theorem upperOff_linear (hn : 0 < n) : Linear (upperOff (K := K) hn) := by
  constructor
  · intro x y
    funext z
    exact (functional_linear (lowerInv hn (ordinaryUnit K hn z)).2).1 x y
  · intro a x
    funext z
    exact (functional_linear (lowerInv hn (ordinaryUnit K hn z)).2).2 a x

def off (hn : 0 < n) : (s : Bool) → (Local s s n → K) → Local s (!s) n → K
  | false => lowerOff hn
  | true => upperOff hn

theorem off_linear (hn : 0 < n) (s : Bool) : Linear (off (K := K) hn s) := by
  cases s
  · exact lowerOff_linear _
  · exact upperOff_linear _

end ThinMatmul.ReaderResidue
