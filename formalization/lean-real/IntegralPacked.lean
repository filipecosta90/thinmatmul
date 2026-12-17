import IntegralAlgebra
import ThinMatmul.PackedFourier
import ThinMatmul.PackedBranch

/-! The packed auxiliary rank over the localized integral Fourier algebra.
The roots in its three grids are exactly the products of the prime-power
digits used by the individual transforms in `IntegralAlgebra.run`. -/
namespace ThinMatmul.IntegralAlgebra
open MultiTensor PackedRestriction
open PackedHistory (Batch Policy all)
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast

variable {M B d w : ℕ} {l : List Batch} {R : Type} [DecidableEq R]

theorem principal_product (hm : 0 < M) (hw : 0 < w) (dv : w ∣ M) :
    Fourier.Principal w (Fourier.root (digits hm hw dv)) := by
  have ok := digits_spec hm hw dv
  have h := Fourier.product_principal _ ok.1
  rw [ok.2.1] at h
  exact h

/-- Each scheduled length divides the one inverted integer. -/
def table (hm : 0 < M) (P : Dimensions) (d : ℕ)
    (positive : ∀ a i, i < d → 0 < P a i)
    (divides : ∀ a i, i < d → P a i ∣ M) : PackedFourier.Table (K hm) P d where
  root a i := if hi : i < d then
    Fourier.root (digits hm (positive a i hi) (divides a i hi)) else 0
  inv a i := (extension hm).c * ((M / P a i : ℕ) : K hm)
  principal a i hi := by
    rw [dite_eq_left hi]
    exact principal_product hm (positive a i hi) (divides a i hi)
  unit a i hi := Fourier.unit_divisor (divides a i hi) _ (unit hm)

/-- The group restriction over the localization. Its copy count is the
same budget as in the arbitrary-field version. -/
theorem packed_group (hm : 0 < M) {T C : Tensor (K hm)} (G : Tree l T C)
    (policy : Policy R l) (hb : 4 ≤ B) (enough : Wide B l d)
    (small : ∀ b ∈ l, b.s ≤ B) (L P : Dimensions) (nd : T.Distinct)
    (positive : ∀ a i, i < d → 0 < P a i)
    (divides : ∀ a i, i < d → P a i ∣ M)
    (room : ∀ a i, i < d → plus (sizes B l) L a i ≤ P a i) :
    let q := table hm P d positive divides
    let r := PackedFourier.auxRank B d l L P q room
    r.terms = budget B d l P ∧ (all l).length = (l.map Batch.M).prod ∧
    Nonempty (Restriction (T.prod (@diag (K hm) _ r.Wire r.eq r.wires))
      ((diag (K hm) (all l)).prod (C.prod (dots (K hm) d L)))) :=
  PackedFourier.group G policy hb enough small L P nd (table hm P d positive divides) room

open PackedBranch (Group Dots Shapes Job batches config times finalDots volume)

variable {s H : ℕ} {bs : List (List Job)} {V : Dots} {F G : Shapes s}

/-- A complete binary group, including its adaptive branch maps, pooled
returns, copy allocation and all three transforms. The localized ring need
only invert the common modulus. -/
def packed_branch (hm : 0 < M) (g : Group s H bs V F G) (A : ℕ) (pos : 0 < H)
    (hb : 4 ≤ B) (enough : Wide B (batches bs) d)
    (small : ∀ b ∈ batches bs, b.s ≤ B) (L P : Dimensions)
    (positive : ∀ a i, i < d → 0 < P a i)
    (divides : ∀ a i, i < d → P a i ∣ M)
    (room : ∀ a i, i < d → plus (sizes B (batches bs)) L a i ≤ P a i) :
    Restriction ((config A V F).tensor (K hm))
      ((config (((batches bs).map Batch.M).prod * (A / budget B d (batches bs) P))
        (times (finalDots H bs V) (volume d L)) G).tensor (K hm)) := by
  let q := table hm P d positive divides
  have f := g.byRank A pos hb enough small (PackedFourier.auxRank B d (batches bs) L P q room)
  rw [PackedFourier.aux_terms,PackedHistory.all_length,Nat.mul_comm (A / _)] at f
  exact f

end
end ThinMatmul.IntegralAlgebra
