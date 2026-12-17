import SectionThreeGroupLater
import SectionThreeSteerStep
import SectionThreeSteerFinish

/-! The induction is monotone in its loss allowance. Reserve enough
for the first, longer root before choosing the remaining scale. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
noncomputable section
namespace ThinMatmul.Border.Grow
open Paired
universe u
open Fine (lg pow size prod pos mono)
open Real
open scoped Classical
open Rate (ell)
open Tail.Toss.Root (factor slope)
open Fine (right goal)
variable {δ : ℝ}

namespace Steer

theorem induct_large (hd : 0 < δ) (hu : δ ≤ 1/4) (L : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ L ≤ R ∧
  ∀ {A Z D x ρ U B : ℝ} {d s w i J : ℕ} {V : Box} {T Δ : ℝ} (K : Type u) [Field K],
    Config δ R A Z D x ρ d → Line δ R A Z x ρ d s w i J V T Δ →
    (10*Z+6*(D+1)+2)*(ell x:ℝ)^3 + U ≤ Tail.Toss.κ ρ*B →
    Earn K V J (size (right ρ x)) (size (goal ρ x + U))
      (value B T s (plan d s w) - (4*((plan d s w).length:ℝ)+2)*(1/x)) := by
  obtain ⟨cp,cu⟩ := rates hd hu
  obtain ⟨R₀,hr₀,build₀⟩ := Half.later_parts cp cu
  let R := max R₀ L
  have rle : R₀ ≤ R := le_max_left ..
  have hr : 1 ≤ R := hr₀.trans rle
  refine ⟨R,hr,le_max_right ..,?_⟩
  intro A Z D x ρ U B d s w i J V T Δ K inst h l price
  induction w using Nat.strong_induction_on generalizing s i J V T Δ with
  | h w ih =>
    by_cases wl : d ≤ w
    case neg =>
      have e := lt_of_not_ge wl
      rw [plan.nil e]
      exact zero_stage h l e price
    have dp : 2 ≤ d := by have := h.dp;omega
    let m := Flex.n d s w
    let ns := plan d (s+m) (w-m)
    let f := fun u => value B (T+u) (s+m) ns
    have xp : 1 ≤ x := by linarith [h.xp]
    have vx : 0 < x := by linarith
    have fx : 0 ≤ 1/x := by positivity
    have ls : 1 ≤ (ell x:ℝ) := by linarith [Fine.big h.hl]
    obtain ⟨lb,ub,_,has,sz⟩ := room h l wl
    have half : Flex.n d s w = w/2 := min_eq_right (by have := l.late;omega)
    obtain ⟨lo,hi⟩ := Flex.steer_target l.state.balance h.sc h.lo h.hi h.big wl ls half
    have hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1 := fun _ => range ..
    obtain ⟨z,toss⟩ := Tail.Toss.Root.exact_reward hd (by linarith [h.xp] : 2≤x)
      ub lo hi (ell_log x) f hf
    rw [←Tail.Toss.Root.mesh_exact] at toss
    have times := Fine.schedule_eq m z
    obtain ⟨I,fit,large,payment⟩ := pay_size hr h.hl h.xp lb ub has l.copies
    have elapsed : m ≤ s := by
      have allocated : 3*d ≤ s+w := by
        rw [l.eq]
        apply Nat.le_floor
        push_cast
        linarith [h.small,Nat.cast_nonneg (α:=ℝ) d]
      have := l.late
      unfold m;omega
    obtain ⟨maxq,parts⟩ := build₀ elapsed h.xp h.hl
      ((mul_le_mul_of_nonneg_right rle (by positivity)).trans lb) ub
    obtain ⟨g,time,spec⟩ := parts.prepare large times
    have dr := parts.losses time
    have gt := ((Nat.cast_le.mpr time).trans maxq).trans
      (mul_le_mul_of_nonneg_right rle (Nat.cast_nonneg _))
    obtain ⟨cost,err,save⟩ := payment g.length gt
    have neg : 1/x^5 ≤ 1/x := one_div_le_one_div_of_le vx
      (le_self_pow₀ xp (by decide : 5 ≠ (0:ℕ)))
    rw [plan.cons dp wl]
    have fee : (4*((m::ns).length:ℝ)+2)*(1/x) = (4*(ns.length:ℝ)+2)*(1/x)+4*(1/x) := by
      rw [List.length_cons,Nat.cast_succ];ring
    change Earn _ _ _ _ _ (value _ _ _ (m::ns) - _)
    rw [fee]
    refine pay (v:=f) (σ:=Flex.choose δ x ρ Δ w V) (c:=slope δ) (C:=factor δ) (l:=ell x)
      spec time sz fit cost err fx (by rw [←mul_div_assoc,div_le_iff₀ vx];linarith [h.xp])
      hf ?_ (range ..).2 (by positivity) ?_
    · rw [future]
      exact le_trans (sub_le_sub_left neg _) toss
    intro W N number b len pass close
    have next := step h l.state half wl (j:=1) le_rfl (by have := h.hl;omega)
      times spec.jobs_good len pass (by simpa using gt) dr close
    have lt : w-m < w := by unfold m Flex.n;omega
    apply ih (w-m) lt (Δ:=Δ+shift (ell x) g.length)
    refine ⟨next,?_,?_,?_,?_,by have := l.late; unfold m Flex.n;omega⟩
    · have t := l.time
      rw [plan.cons dp wl,List.length_cons] at t
      unfold m;omega
    · unfold m Flex.n;omega
    · have := l.eq;unfold m Flex.n;omega
    rw [next_credit (show m≤w by unfold m Flex.n;omega)]
    exact (save _ (Partition.retain h.hl gt le_rfl)).trans number

end Steer
end ThinMatmul.Border.Grow
