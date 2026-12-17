import TiltSafe
import TiltFactoryEngine
import TiltFees

/-! Every trial in the actual search is covered. The trial charge
includes the whole proposed script even when its width is rejected. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real Filter
variable {A C D ρ δ x y z H S E w : ℝ} {M n u v L B m d r t a b K : ℕ}


def instructions : Charge t L :=
  fun g M hm s a b xs => 1 + trialCharge a b (g.execute M hm s.1 s.2.1 s.2.2) xs

theorem instructions_bound (deg : Stations.Covers L B) :
    ∃ F, Poly F ∧ Controlled (instructions (t:=t) (L:=L)) F := by
  obtain ⟨r,h⟩ := per_trial B
  refine ⟨_,(Poly.constant 1).add ((Poly.linear.add (Poly.constant 2)).power r),?_⟩
  intro n u v g M hm s a b ha hb xs hit
  apply Nat.add_le_add_left
  exact h _ ha hb (g.secure deg hm s.1 s.2.1 s.2.2) xs hit

def Joint (f : Charge t L) :=
  ∃ k : ℕ, ∀ g : Engine t L, ∀ a b : ℕ, 0 < a → 0 < b → total f g a b ≤ (a*b+2)^k

theorem Controlled.joint {f : Charge t L} {F : ℕ → ℕ} (h : Controlled f F)
    (p : Poly F) : Joint f := by
  obtain ⟨k,b⟩ := bill_poly p
  exact ⟨k,fun g _ _ ha hb => (total_le h g ha hb).trans (b _)⟩

theorem instructions_joint (deg : Stations.Covers L B) :
    Joint (instructions (t:=t) (L:=L)) := by
  obtain ⟨_,p,b⟩ := instructions_bound (t:=t) deg
  exact b.joint p

theorem source_joint (deg : CoversSeeds L B) : Joint (source (t:=t) deg) :=
  Controlled.joint (source_controlled deg) (sourceLimit_poly ..)

theorem seed_joint (deg : CoversSeeds L B) : Joint (seedCharge (t:=t) deg) :=
  Controlled.joint (seedCharge_controlled deg) (seedLimit_poly ..)

theorem Stations.available (L : ℕ) : ∃ B, Stations.Covers L B :=
  universal_degree L (2+2*Flat.Tilt.cost L)

end ThinMatmul.Cascade.Compile.Guarded.First
