import LiveRing
import VectorBranchLocal

/-! Recover integral coefficients without choosing preimages.
A denominator is a positive integer embedded in the free module.
Divide coordinates of a representative by that denominator. The
rounded coordinates are independent of the representative, and
exact on elements known to be integral. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 450000
namespace ThinMatmul.IntegralAlgebra
open VectorBranch
open GradedExpansion.Plan (sumOn)
namespace Recover

section
variable {R : Type} [Lean.Grind.CommRing R] {l M : ℕ}
local instance ring (R : Type) [Lean.Grind.CommRing R] : CommRing R := wiredRing R
variable (D : Copies.Coordinates ℤ R l)

private theorem represented (hm : 0 < M) (u : Submonoid.powers (D.embed (M:ℤ))) :
    ∃ a : ℤ, 0 < a ∧ u.val = D.embed a := by
  obtain ⟨u,⟨n,rfl⟩⟩ := u
  use (M:ℤ)^n
  refine ⟨pow_pos (by exact_mod_cast hm) n,?_⟩
  change (D.embed (M:ℤ))^n = D.embed ((M:ℤ)^n)
  induction n with
  | zero => rw [pow_zero,pow_zero,D.embed_one]
  | succ n ih => rw [pow_succ,pow_succ,ih,D.mul]

private theorem compatible (hm : 0 < M) (i : Fin l)
    {a c : R} {b d : Submonoid.powers (D.embed (M:ℤ))}
    (h : Localization.r _ (a,b) (c,d)) :
    D.coord i a / D.coord D.index b.val = D.coord i c / D.coord D.index d.val := by
  obtain ⟨u,h⟩ := Localization.r_iff_exists.mp h
  obtain ⟨s,pos,eq⟩ := represented D hm u
  obtain ⟨x,px,bx⟩ := represented D hm b
  obtain ⟨y,py,dy⟩ := represented D hm d
  change u.val * (d.val * a) = u.val * (b.val * c) at h
  rw [eq,bx,dy,mul_comm (D.embed s),mul_comm (D.embed s),
      mul_comm (D.embed y),mul_comm (D.embed x)] at h
  have q := congrArg (D.coord i) h
  simp only [D.linear] at q
  have cross := mul_right_cancel₀ pos.ne' q
  rw [bx,dy,D.retract,D.retract,← Int.mul_ediv_mul_of_pos_left _ _ py,
      cross,mul_comm x,Int.mul_ediv_mul_of_pos_left _ _ px]

def quotients (hm : 0 < M) (v : Localization (Submonoid.powers (D.embed (M:ℤ)))) (i : Fin l) : ℤ :=
  Localization.liftOn v (fun a b => D.coord i a / D.coord D.index b.val)
    (fun h => compatible D hm i h)

def restore (hm : 0 < M) (v : Localization (Submonoid.powers (D.embed (M:ℤ)))) : R :=
  sumOn (List.finRange l) fun i => D.base i * D.embed (quotients D hm v i)

theorem restore_mk (hm : 0 < M) (x : R) :
    restore D hm (Localization.mk x 1) = x := by
  have step (i : Fin l) : quotients D hm (Localization.mk x 1) i = D.coord i x := by
    change D.coord i x / D.coord D.index 1 = _
    rw [← D.embed_one,D.retract,Int.ediv_one]
  unfold restore
  simp only [step]
  exact D.expand x
private theorem restore_at (hm : 0 < M) (x : R) {b : R} (hb : D.embed (M:ℤ) = b)
    (e : Localization (Submonoid.powers (D.embed (M:ℤ))) = Localization (Submonoid.powers b)) :
    restore D hm (e.mpr (Localization.mk x 1)) = x := by
  subst b
  exact restore_mk D hm x

end

attribute [local instance] Lean.Grind.Semiring.natCast

def integral {m : ℕ} (hm : 0 < m) (v : K hm) : E m := by
  apply restore (tower m).D hm
  rw [(tower m).D.embed_nat]
  exact v

theorem integral_embed {m : ℕ} (hm : 0 < m) (x : E m) :
    integral hm ((extension hm).h.map x) = x := by
  unfold integral
  exact restore_at (tower m).D hm x ((tower m).D.embed_nat _) _

end Recover
end ThinMatmul.IntegralAlgebra
