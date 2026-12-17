import TiltExplore
import StraightTileCode

/-! Crop the best qualifying trial, or use the direct product if
its exact price is smaller. This is a total integer program. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real Filter
variable {A C D ρ δ x y z H S E w : ℝ} {M n u v L m d r t a b K : ℕ}

open Straight (Bilinear)
namespace Engine

def fallback (a b k : ℕ) : Straight.Output a b k :=
  ⟨Bilinear.directCode a b k, Bilinear.direct_eq a b k, (Bilinear.directCode_spec ..).1⟩

theorem fallback_work (a b k : ℕ) : (fallback a b k).P.work = 2*(a*k*b) := by
  obtain ⟨_,p,l,r,o⟩ := Bilinear.directCode_spec a b k
  rw [fallback,Bilinear.work]
  dsimp only
  rw [p,l,r,o]
  omega

def crop (p : Candidate a b K) : Straight.Output a b K :=
  let Q := p.val.plan.emit
  ⟨Q.P.cropCode le_rfl le_rfl p.property,Q.eq,
    (Bilinear.cropCode_spec Q.P Q.ok le_rfl le_rfl p.property).1⟩

theorem crop_work (p : Candidate a b K) : (crop p).P.work = price p :=
  (Bilinear.cropCode_spec p.val.plan.emit.P p.val.plan.emit.ok le_rfl le_rfl p.property).2.2

def build (g : Engine t L) (a b K : ℕ) : Straight.Output a b K :=
  match g.get a b K with
  | none => fallback a b K
  | some p => if price p ≤ 2*(a*K*b) then crop p else fallback a b K

theorem direct (g : Engine t L) (a b K : ℕ) : (g.build a b K).P.work ≤ 2*(a*K*b) := by
  rw [build]
  split
  · exact (fallback_work ..).le
  · split
    · rw [crop_work]; assumption
    · exact (fallback_work ..).le

theorem use (g : Engine t L) (h : Under (g.get a b K) H) : ((g.build a b K).P.work:ℝ) ≤ H := by
  obtain ⟨p,ok,v⟩ := h
  rw [build,ok]
  dsimp only
  split
  · rwa [crop_work]
  · rename_i gt
    rw [fallback_work]
    exact (Nat.cast_le.mpr (le_of_not_ge gt)).trans v

end Engine
end ThinMatmul.Cascade.Compile.Guarded.First
