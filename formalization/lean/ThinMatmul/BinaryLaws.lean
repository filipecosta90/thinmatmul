import ThinMatmul.BatchRestrictionCells

/-!
# Local data used by the two-label batch

The ordinary label is 0 and exchange is 3, so the existing child
lengths and schedules still apply. A parent dot has p+1 coordinates,
and an ordinary child dot has p+2 coordinates.
-/
namespace ThinMatmul.BinaryBatch
open Lean.Grind ThinMatmul.Panel ThinMatmul.Interpolate ThinMatmul.BatchRestriction
universe u

structure Laws (K : Type u) [CommRing K] (p a b c r : Nat) where
  slice : Nat → Local (p+2) → Local (p+2) → Fin 4 → Fin 4 → K
  inputMap : Fin 4 → Local (p+2) → Cell p (b+r) → K
  outputMap : Fin 4 → Local (p+2) → Cell p (b+r+a) → K
  lower : ∀ {t : Nat}, t ≤ a → ∀ (x y : Local (p+2)) (l j : Fin 4),
    x.2 < sourceLength a b c l → (l = 0 ∨ l = 3) → (j = 0 ∨ j = 3) → l < j →
    slice t x y l j = 0
  diagonal : ∀ {t : Nat}, t ≤ a → ∀ (x y : Local (p+2)) (l : Fin 4),
    x.2 < sourceLength a b c l → y.2 < targetLength a b c l → (l = 0 ∨ l = 3) →
    slice t x y l l = child t x y l
  factor : ∀ (t : Fin (a+1)) (x y : Local (p+2)) (l j : Fin 4),
    x.2 < sourceLength a b c l → y.2 < targetLength a b c j →
    (l = 0 ∨ l = 3) → (j = 0 ∨ j = 3) →
    total (cells p (b+r)).entries (fun i =>
      total (cells p (b+r+a)).entries (fun o =>
        coefficient t i o * (inputMap l x i * outputMap j y o))) =
      slice t.val x y l j

end ThinMatmul.BinaryBatch
