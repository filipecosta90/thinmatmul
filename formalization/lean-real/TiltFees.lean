import TiltTotal
import TiltDirectPage
import TiltDirectExtra
import TiltDirectBezout
import TiltPlain
import PowerPass

/-! The charges below cover each of the three depths actually inspected. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real Filter
variable {A C D ρ δ x y z H S E w : ℝ} {M n u v L B m d r t a b K : ℕ}

open Flat (scaleCost)

noncomputable def source (deg : Allows L (scaleCost L) B) : Charge t L :=
  fun {n _ _} g M hm s a b xs =>
    match xs with
    | (q,u,v,_,_)::(r,h,w,_,_)::(z,x,y,_,_)::_ =>
      let N := 8*(a*b)
      let first := if pos : 1 ≤ M then
          if e : Φ n ≤ q ∧ q ≤ u*v then
            g.top.directCost g.large s.1 M hm pos q e.1 u v e.2 +
              g.top.directExtraCost g.large s.1 M hm pos q e.1 u v e.2 +
              g.top.directBezout g.large s.1 M hm pos q e.1 u v e.2
          else 0
        else singleFee deg N (g.base.point g.large s.1) q u v
      first + singleFee deg N (g.middle.point g.large s.2.1) r h w +
        singleFee deg N (g.bottom.point g.large s.2.2) z x y
    | _ => 0

noncomputable def sourceLimit (L B N : ℕ) :=
  Flat.directLimit (scaleCost L) B (8*N) + Flat.directExtraLimit (scaleCost L) B (8*N) +
    Flat.directBezoutLimit (scaleCost L) B (8*N) + maxFee (scaleCost L) B (8*N) +
    maxFee (scaleCost L) B (8*N) + maxFee (scaleCost L) B (8*N)

theorem sourceLimit_poly (L B : ℕ) : Poly (sourceLimit L B) := by
  let C := scaleCost L
  obtain ⟨s,cost⟩ := (Flat.ceiling_poly C B).add ((Flat.projectCap_poly C B).add (Flat.scan_poly C B))
  have e := (Poly.constant 8).mul Poly.linear
  have x : Poly (fun N => maxFee C B (8*N)) := by
    obtain ⟨r,b⟩ := (e.add (Poly.constant 2)).power s
    exact ⟨r,fun N => (cost (8*N)).trans (b N)⟩
  exact (((((Flat.directLimit_eight C B).add (Flat.directExtraLimit_eight C B)).add (Flat.directBezoutLimit_eight C B)).add x).add x).add x

theorem source_controlled (deg : Allows L (scaleCost L) B) :
    Controlled (source (t:=t) deg) (sourceLimit L B) := by
  intro n i j g M hm s a b ha hb xs hit
  obtain ⟨q,u,v,_,_,xs,rfl,x,xu,xv,_,_,hit,amp⟩ := unroll hit (N:=8*(a*b)) le_rfl
  obtain ⟨r,_,_,_,_,xs,rfl,y,yu,yv,_,_,hit,amp⟩ := unroll hit amp
  obtain ⟨z,_,_,_,_,_,rfl,w,wu,wv,_,_,_,_⟩ := unroll hit amp
  simp only [source,sourceLimit]
  refine Nat.add_le_add (Nat.add_le_add ?_ (one_power _ y yu yv deg)) (one_power _ w wu wv deg)
  split
  · next pos =>
    split
    · next e =>
      have d := deg n (by have := g.base.large;omega)
      exact le_trans (Nat.add_le_add (Nat.add_le_add (g.top.directCost_le g.large s.1 M hm pos q e.1 u v e.2 d x xu xv)
        (g.top.directExtraCost_le g.large s.1 M hm pos q e.1 u v e.2 d x xu xv))
        (g.top.directBezout_le g.large s.1 M hm pos q e.1 u v e.2 d x xu xv))
        (Nat.le_add_right ..)
    exact Nat.zero_le _
  exact (one_power _ x xu xv deg).trans (Nat.le_add_left ..)
end ThinMatmul.Cascade.Compile.Guarded.First
