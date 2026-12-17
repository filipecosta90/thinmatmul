import SectionThreeHalfHalving
import SectionThreeSteerInduct
import SectionThreeSteerStart
import SectionThreeSteerSuffix
import SectionThreeSteerPay
import SectionThreeSeed
import GrowSurplus

/-! The repeated-halving roots share a single
occupation test. Keep the first root in the list when applying the
anti-concentration estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400
noncomputable section
namespace ThinMatmul.Border.Grow.Half
open Filter Real Paired
open Fine (pow lg)
open Tail.Toss.Root (factor slope Pass occupation)
open Rate (ell)
open Tail.Toss (κ)
universe u
variable {δ : ℝ}

theorem supply (hd : 0<δ) (hs : δ≤1/128) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ᶠ x : ℝ in atTop, Window.{u} δ H x x := by
  have hu : δ ≤ 1/4 := by linarith
  obtain ⟨R,hr,large,all⟩ := Steer.induct_large.{u} hd hu ((⌈12000/Flex.c δ⌉₊:ℝ)^2 + factor δ)
  obtain ⟨A,Z,D,sc,ends,high⟩ := scale_up hd hu hr
  let H := 10*Z+6*(D+1)+2
  refine ⟨H,by unfold H;linarith [sc.bp,sc.mp],?_⟩
  filter_upwards [config_exists sc ends high hr,narrow_seed.{u} hd hs,
    eventual_budget hd (show 1 ≤ 12*R+1 by linarith),
    eventual_budget hd (show 1 ≤ D+1 by linarith [sc.mp])] with x e panels budget smallD
  obtain ⟨hx,d,room,slack,choose⟩ := e
  let w := ⌊2*x-2*d⌋₊
  let n := w/2
  let ns := plan d n (w-n)
  have cfg₀ := choose (1/2) (by linarith) (by linarith)
  have p : Start R x d w n := start cfg₀ budget.2.2.2 rfl rfl
  refine ⟨halves d w,?_⟩
  have hd₂ : 2 ≤ d := by have := cfg₀.dp;omega
  have dw : d ≤ w := p.dn.trans (Nat.div_le_self w 2)
  rw [← all_halves (n:=n) hd₂ dw rfl]
  refine ⟨p.length,p.total,⟨n,List.mem_cons_self,p.large⟩,?_⟩
  intro B U q b q1 q2 b1 b2 occ ρ lo up step K inst
  have cfg := choose ρ lo up
  have dlo : δ ≤ (1:ℝ)/2 := by linarith
  have dhi : (1:ℝ)/2 ≤ 1-δ := by linarith
  have cp : 0<Flex.c δ := by unfold Flex.c; positivity
  have cd : Flex.c δ ≤ δ := by
    unfold Flex.c
    have h := pow_le_of_le_one hd.le (show δ≤1 by linarith) (show (3:ℕ)≠0 by decide)
    linarith
  have dl : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by have := cfg.dp;omega)
  have small : 1/x≤1/8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨V,r,rank,paid,init,row,col⟩ := Fine.seed (panels d room K) hd
    dlo dhi cp cd dl (by positivity) slack small
  have seed := Steer.initial cfg (rfl : w=⌊2*x-2*d⌋₊) dw smallD.2.2.2 init
    (Steer.square_seed row col)
  have half : Flex.n d w w = w/2 := min_eq_right (by omega)
  obtain ⟨low,highσ⟩ := Flex.steer_target seed.balance sc lo up cfg.big dw
    (by linarith [Fine.big cfg.hl] : 1 ≤ (ell x:ℝ)) half
  refine forest_at (U:=U) hd hu budget.1 budget.2.1 b1 b2 lo up q1 q2 rank paid
    (initial_volume row col) cfg.small ?_
  intro J hJ
  have copies := (Fine.mono p.spent).trans hJ
  have size := (mul_le_mul_of_nonneg_right high
    (by positivity : 0 ≤ (ell x:ℝ)^3)).trans cfg.big
  let loss := (4*(ns.length:ℝ)+2)*(1/x)
  let v := fun t => value B t n ns
  have likely : value B 0 0 (n::ns) ≤ Occupancy.occupy (Tail.Toss.times n) false v := by
    rw [future]
    simp only [zero_add]
    exact le_rfl
  have xp : 0 < x := by linarith
  have price : loss + 4*(1/x) ≤ 42*(ell x:ℝ)/x := by
    have len := p.length
    rw [List.length_cons,Nat.cast_succ] at len
    unfold loss
    rw [←add_mul,←mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by linarith only [len,Fine.big cfg.hl]) xp.le
  have need : 1/q-b ≤ value B 0 0 (n::ns) - (loss+4*(1/x)) := by
    refine occ.trans ?_
    simpa only [value,Nat.cast_zero,zero_add] using sub_le_sub_left price (value B 0 0 (n::ns))
  refine Earn.less (half_pay (K:=K) (v:=v) (a₀:=loss) hd hu hr large cfg.hl cfg.xp size
    p.scale p.dn p.bound low highσ init copies (fun _ => range ..) likely (range ..).2
    (by unfold loss;positivity) ?_) need
  intro W m many a z times good len pass t ht dr close
  have line := Steer.suffix cfg (rfl : w = _) (rfl : n = w/2)
    p.dn seed many times good len pass ht dr close
  exact all K cfg line step

theorem half_sharp (δ : ℝ) (hd : 0 < δ) (_hu : δ ≤ 1/4) : Sharp.{u} δ := by
  let ν := min δ (1/128)
  have pos : 0 < ν := lt_min hd (by norm_num)
  have le : ν ≤ δ := min_le_left ..
  obtain ⟨H,hH,run⟩ := supply.{u} pos (min_le_right ..)
  let A := 4000*(H/(8*ν^2)+10)+42
  have nn : 0 ≤ H/(8*ν^2) := by have := zero_le_one.trans hH; positivity
  have ha : 1 ≤ A := by unfold A; linarith
  refine ⟨64*A,by linarith,?_⟩
  filter_upwards [run,eventual_budget pos ha,eventually_ge_atTop (1024:ℝ)]
    with y w budget hy
  have small : A*((ell y:ℝ)^3+0)/√y ≤ 1/6 := by
    rw [add_zero]
    exact budget.2.2.2
  intro ρ lo hi K inst
  have r := w.surplus pos hy hH (le_refl 0) small ρ (by linarith) (by linarith) K
  rw [mul_assoc 64 A,mul_div_assoc 64]
  simpa only [Bound,add_zero] using r

end ThinMatmul.Border.Grow.Half

namespace ThinMatmul.Border.Grow
open Real
universe u

theorem narrow_border_threshold {a b : ℝ} (ha : 0<a) (hb : b<2) :
    ∃ C : ℝ, 0 < C ∧ ∀ p₁ p₂ : ℝ, a ≤ p₁ → p₁ ≤ b → p₁+p₂=2 →
      ∀ N : ℝ, 2 ≤ N → ∀ (K : Type u) [Field K],
        ∃ r : ℕ, Ranked r (multiplication K ⌈N^p₁⌉₊ ⌈N^p₂⌉₊ ⌈N^(p₁*p₂/2)⌉₊) ∧
          (r:ℝ) ≤ (2+C*Rate.h (logb 2 N)^3/√(logb 2 N))*N^2 :=
  of_sharp Half.half_sharp ha hb

theorem narrow_border_square :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ k : ℕ, k ≤ ⌈√(N:ℝ)⌉₊ →
      ∀ (K : Type u) [Field K], ∃ r : ℕ, Ranked r (multiplication K N N k) ∧
        (r:ℝ) ≤ (2+C*Rate.h (logb 2 N)^3/√(logb 2 N))*(N:ℝ)^2 :=
  square_of_sharp Half.half_sharp

end ThinMatmul.Border.Grow
end
