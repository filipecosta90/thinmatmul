import ThinMatmul.WindowScanRead
import ThinMatmul.WindowCharge

/-!
# A shared table for a whole dyadic reader block

For the actual rounded power t and number of roots d, the same
packet code works for every batch size at least q, independent of
the arrays. The work is charged per padded input volume. The depth,
tests, score cap and network costs are absorbed into one polynomial.
-/
namespace ThinMatmul.ReaderPolicy.DyadicBlock.Budget
open Lean.Grind Std BlockVariance BlockVariance.Reader Layer WeightedScan GradedMoments
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {N d b k φ q t : Nat}
    {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] (w : Budget K N d b k)

theorem generated (E : Exponential A) (localExp : LocalBounds E)
    (params : WideList.Parameters N φ q t d) (hk : k ≤ N) :
    ∃ c : w.Packets A t, ∀ (h B : Nat), q ≤ B →
      let m := (w.ports h).size
      w.cost fieldBias h c B ≤ B*m^t*N^265 ∧
      ∀ X : Fin B → w.Input h t,
        let data := w.fill fieldBias h c X
        (data.length:A) ≤ ((N^15:Nat):A)*2*(m:A)^t*E.e (-(2*(t:A)*gap A N (2*d))) ∧
        ∀ (i : Fin B) (z : w.Address h t) (y : K),
          w.fromTable (fieldBias (A := A)) h X data i z y = w.target h (X i) z * y := by
  obtain ⟨c⟩ := w.packets A params.positive.2.1
  refine ⟨c,fun h B hb => ?_⟩
  obtain ⟨ht,hd,large,many⟩ := params.scan_conditions hb
  refine ⟨Nat.le_trans (w.cost_bound fieldBias h c E localExp ht large many)
    (w.charge_bound hd hk _ _ _),?_⟩
  intro X
  refine ⟨Std.le_trans (w.table_size fieldBias h c X E localExp) ?_,
    w.read_value fieldBias h c X⟩
  exact OrderedRing.mul_le_mul_of_nonneg_right
    (OrderedRing.mul_le_mul_of_nonneg_right
      (OrderedRing.mul_le_mul_of_nonneg_right
        (OrderedRing.natCast_le_natCast_of_le _ _ (w.tests_bound hd hk)) (by grind))
      (by rw [← Semiring.natCast_pow]; exact OrderedRing.natCast_nonneg))
    (E.nonneg _)

end ThinMatmul.ReaderPolicy.DyadicBlock.Budget
