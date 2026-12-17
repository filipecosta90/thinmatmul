import MeshDecode
import MeshBatch

/-! An accepted batch comes from five integers. No real representation
of a shape has to appear in the program that selects its circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh
open Scale
open Splits.Mesh (Guard makeSize emit)
open ShortListScale (Φ)
open Population (r ell)
open SingleRun (loan)
open ThinMatmul.Shape (gain)
variable {a b c n d i j k M B : ℕ} {s : Size}

inductive Issued : {n d : ℕ} → {s : Size} → {B : ℕ} → Itinerary s 150001 B n d → Prop where
  | ints {a b c n d : ℕ} (h : Guard a b c n d) (size : a ≤ (n+2)^2) :
      Issued (emit a b c n d h)

theorem Issued.small {u : Itinerary s 150001 B n d} (h : Issued u) :
    B = 300001 ∧ (4*loan 300000 n)^3 ≤ n^2 ∧ 513 ≤ n ∧ n*r n*ell n ≤ d ∧ d ≤ n^5 := by
  cases h with
  | ints e _ => exact ⟨rfl,e.tiny,e.big,e.many,e.cap⟩

end ThinMatmul.Aspect.Mesh
