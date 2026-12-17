import IntegralActual
import ThinMatmul.PackedFourierSpare

/-! Hold out the shear digits before the first group. Every division
within the chain is performed on the active population. At the exit
restore the independent copy index and discard the excess copies. -/
namespace ThinMatmul.IntegralAlgebra
open MultiTensor SmoothOrders PackedFourier BudgetTransfer
open PackedBranch (Shapes)
open Population (ell r)
open SingleRun (Three transforms)
open SingleRun.Spare (start reserved)
open RunLoans (Tickets CoreResult final)
noncomputable section
variable {μ : ℕ}
variable {n d C m p H : ℕ} {a : Three n d μ}
  {ts us vs : List Ticket} {F G : Shapes (2*d)} {w : needed n a.lists → ℕ}

def activeCopies (C : ℕ) (a : Three n d μ) := SingleRun.run n (start C n d) a.lists
def spareProducts (C n d : ℕ) :=
  reserved n d * start C n d * 2^(C*d) * 2^(C*d) * 2^(C*d) * reservation n (2^n)^(2*d)

namespace Prepared
variable (b : Prepared n d μ a (ts ++ us ++ vs) F G)
  (R : Reserved n H (lengthAt n a.lists) p m w)
  (result : CoreResult C a) (tickets : Tickets a ts us vs) (hk : 10504 ≤ C)

def active_rank (reader : PackedBranch.Group.Reader (K R.1) := PackedBranch.Group.direct _) :
    Rank (OuterBlocks.simultaneous (K R.1) (activeCopies C a)
      (final C a 1) (final C a 2) (final C a 0)) :=
  b.rank R (start C n d) (RunLoans.initial C d) le_rfl
    (balance result tickets 1) (balance result tickets 2) (balance result tickets 0) reader

include b hk in
theorem restored :
    actualCopies C a ≤ reserved n d * activeCopies C a :=
  (SingleRun.Spare.three_runs a (by have := b.hn; omega) b.hm b.hd b.hu hk).2.2.2.1

def spare_rank (reader : PackedBranch.Group.Reader (K R.1) := PackedBranch.Group.direct _) :
    Rank (OuterBlocks.simultaneous (K R.1) (actualCopies C a)
      (final C a 1) (final C a 2) (final C a 0)) :=
  restoreRank (reserved n d) (b.active_rank R result tickets reader) (b.restored hk)

theorem spare_terms (reader : PackedBranch.Group.Reader (K R.1) := PackedBranch.Group.direct _) :
    (b.spare_rank R result tickets hk reader).terms = spareProducts C n d := by
  rw [spare_rank,restore_terms]
  have e : (b.active_rank R result tickets reader).terms =
      start C n d * 2^(C*d) * 2^(C*d) * 2^(C*d) * reservation n (2^n)^(2*d) :=
    b.rank_terms R (start C n d) (RunLoans.initial C d) le_rfl
      (balance result tickets 1) (balance result tickets 2) (balance result tickets 0) reader
  rw [e,spareProducts]
  simp only [Nat.mul_assoc]

include b hk in
theorem spare_precision :
    let D := 2^(SingleRun.Spare.volume n d)
    products C n d ≤ spareProducts C n d ∧
    D * spareProducts C n d ≤ (D+1) * products C n d := by
  obtain ⟨_,e,le,_,_⟩ :=
    SingleRun.Spare.three_runs a (by have := b.hn; omega) b.hm b.hd b.hu hk
  let D := 2^(SingleRun.Spare.volume n d)
  let z := 2^(C*d) * 2^(C*d) * 2^(C*d) * reservation n (2^n)^(2*d)
  have h : products C n d = entries C n d * z := by
    simp only [products,z,Nat.mul_assoc]
  have h' : spareProducts C n d = reserved n d * start C n d * z := by
    simp only [spareProducts,z,Nat.mul_assoc]
  change products C n d ≤ spareProducts C n d ∧
    D * spareProducts C n d ≤ (D+1) * products C n d
  rw [h,h',← Nat.mul_assoc D,← Nat.mul_assoc (D+1)]
  exact ⟨Nat.mul_le_mul_right _ e,Nat.mul_le_mul_right _ le⟩

theorem spare_size (reader : PackedBranch.Group.Reader (K R.1) := PackedBranch.Group.direct _) :
    ((b.spare_rank R result tickets hk reader).terms : ℝ) ≤
      area (actualCopies C a) (final C a 1) (final C a 2) * factor (7*C+10267) d := by
  have hd : 0 < d := lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos
    (lt_of_lt_of_le (by decide : 0 < 513) b.hn) (Population.mesh_size (by have := b.hn; omega)).1)
    (Population.ell_pos n)) b.hd
  let D := 2^(SingleRun.Spare.volume n d)
  have h : spareProducts C n d ≤ products C n d * 2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < D from Nat.two_pow_pos _)
    refine (b.spare_precision hk).2.trans ?_
    rw [Nat.mul_comm _ 2,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by have : 0 < D := Nat.two_pow_pos _; omega)
  rw [b.spare_terms R result tickets hk reader]
  have bound := b.product_bound result hk
  have h' : (2:ℝ) ≤ factor 1 d := by simpa using BudgetTransfer.absorb 1 hd
  refine (show (spareProducts C n d:ℝ) ≤ products C n d * (2:ℝ) by exact_mod_cast h).trans ?_
  refine (mul_le_mul bound h' (by norm_num) ((Nat.cast_nonneg _).trans bound)).trans_eq ?_
  rw [mul_assoc,← BudgetTransfer.add]
  ring_nf

open GroupedCopies (Target)
open StoppedList (Input)

open Layer IntegralLayers

set_option maxHeartbeats 800000 in
/-- The contraction in the sparse one-factor certificate, using the
independent shear digits restored. Each program only has to realize its own rows. -/
theorem spare_valid {J S U W : Type} [DecidableEq U] [DecidableEq W] {P Q B : ℕ}
    (layout : WindowPower.Unpadded.Layout J S)
    (X : StepList R.1 S P) (Y : StepList R.1 U Q) (Z : StepList R.1 W B)
    (key : J → Option (Input (actualCopies C a) (final C a 1) (final C a 2)))
    (loadY : Input (actualCopies C a) (final C a 2) (final C a 0) → U)
    (loadZ : Input (actualCopies C a) (final C a 1) (final C a 0) → W)
    (ports : Fin (b.spare_rank R result tickets hk).terms → S × U × W)
    (leftOk : ∀ i w,
      Layer.run (raw X) ((extension R.1).h.map ∘ PowerDigits.start layout key i) (ports w).1 =
        (b.spare_rank R result tickets hk).formula.maps.left i
          ((b.spare_rank R result tickets hk).wires.get w))
    (rightOk : ∀ j w,
      Layer.run (raw Y) ((extension R.1).h.map ∘ Transpose.basis (loadY j)) (ports w).2.1 =
        (b.spare_rank R result tickets hk).formula.maps.right j
          ((b.spare_rank R result tickets hk).wires.get w))
    (outOk : ∀ o w,
      Layer.run (raw Z) ((extension R.1).h.map ∘ Transpose.basis (loadZ o)) (ports w).2.2 =
        (b.spare_rank R result tickets hk).formula.maps.out o
          ((b.spare_rank R result tickets hk).wires.get w))
    (i : Input (actualCopies C a) (final C a 1) (final C a 2))
    (j : Input (actualCopies C a) (final C a 2) (final C a 0))
    (o : Input (actualCopies C a) (final C a 1) (final C a 0)) :
    contraction ((List.finRange (b.spare_rank R result tickets hk).terms).map ports)
      (Layer.run (raw X) ((extension R.1).h.map ∘ PowerDigits.start layout key i))
      (Layer.run (raw Y) ((extension R.1).h.map ∘ Transpose.basis (loadY j)))
      (Layer.run (raw Z) ((extension R.1).h.map ∘ Transpose.basis (loadZ o))) =
        (extension R.1).h.map ((tower m).D.embed ((Target (actualCopies C a) (final C a 1) (final C a 2) (final C a 0)).coeff i j o)) :=
  PackedFourier.contract (hom R.1) (b.spare_rank R result tickets hk) ports i j o
    _ _ _ (leftOk i) (rightOk j) (outOk o)

end Prepared
end
end ThinMatmul.IntegralAlgebra
