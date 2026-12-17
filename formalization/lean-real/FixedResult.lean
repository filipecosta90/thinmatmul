import FieldShapes
import FixedWide

/-! Both exact fixed-point bounds with the charges instantiated.
All matrices of one instance can use the same polynomial bound on
the components, independently of their binary point positions. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4200
namespace ThinMatmul.WordRAM.Fixed
open PackedRam (width lanes rowOrder times matrix)
open PackedRam.Integer (bits bits_bound room recover magnitude center map_rows)
open Straight (Grid)
open Signed (coeff encodeInt)
variable {n m d e f a b c v H C h k W L D t : ℕ}

open Real Filter Aspect

theorem clock :
    (∀ β : ℝ, 0 ≤ β → β < 1/2 →
      ∃ (src : Supplier) (D t : ℕ), 0 < t ∧ src.Registered ∧
        ∀ J : ℕ, Packed src D t J β) ∧
    ∃ T : Mesh.Tariff, Mesh.Measured T ∧ ∀ B : ℝ, 1/2 ≤ B →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop, ∀ β : ℝ, 1/2 ≤ β → β ≤ B →
        ∀ J H : ℕ, H ≤ n^J → General (Mesh.checking T) T J n H β
          (1+β+1/(4*β)+M*(logb 2 (logb 2 n)/logb 2 n)^(2/5:ℝ)) := by
  obtain ⟨T,meas⟩ := Mesh.billing (C:=150001) (@Mesh.Issued)
  exact ⟨fun _ => thin,T,meas,fun _ => columns (Mesh.checking T) T⟩

end ThinMatmul.WordRAM.Fixed
