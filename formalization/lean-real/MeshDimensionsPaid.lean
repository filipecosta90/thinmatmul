import MeshClock
/-! One integer function of the three dimensions gives the orientation,
the biadditive identity and the absolute growing-aspect bound. -/
set_option exponentiation.threshold 1024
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
open Splits.Mesh (accept accept_iff)
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

open Real (logb)
open Lean.Grind Universal
universe u v w

theorem correct {U : Type u} {V : Type v} {W : Type w}
    [IntModule U] [IntModule V] [IntModule W] (μ : Biadditive U V W)
    (x : Straight.Grid a b → U) (y : Straight.Grid b c → V) (i : Straight.Grid a c) :
    (build a b c).P.eval μ x y i =
      ((List.finRange b).map (fun j => μ.apply (x (i.1,j)) (y (j,i.2)))).sum :=
  Straight.Bilinear.universal (build a b c).valid μ x y i

theorem integer_sides (T : Tariff) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ a b c : ℕ, 0<a → 0<b → 0<c →
      ∃ s : Size, [logb 2 a,logb 2 b,logb 2 c].Perm [s.a,s.b,s.c] ∧
        ((build a b c).P.work:ℝ) ≤ 2^(s.x + D*(1+s.err)) := by
  obtain ⟨D,hd,f⟩ := generated T
  have g : AnyShape D :=
    fun s a b c p => ⟨_,(build (side a) (side b) (side c)).valid,f s _ _ _ p⟩
  refine ⟨D,hd,?_⟩
  intro a b c ha hb hc
  obtain ⟨s,p,_⟩ := g.dimensions ha hb hc
  have h := f s _ _ _ p
  rw [side_log ha,side_log hb,side_log hc] at h
  exact ⟨s,p,h⟩

end ThinMatmul.Aspect.Mesh
