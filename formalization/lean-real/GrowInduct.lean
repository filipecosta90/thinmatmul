import GrowValue
import GrowPaySize
import GrowAdvance
import TossRootExact

/-! At each entry we first choose the proportion, then fix one
target tape with sufficient expected continuation value. Each
terminal state is charged only for rows it can actually supply. -/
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
variable {K : Type u} [Field K] {ι : Type} {F H B I t n r q d J m p k : ℕ}
    {τ ε α ρ D R : ℝ} {V W : Box}
    {L U : Gains} {a : Tail.Jobs} {g : Chunks}
variable {δ x y b E G Z ν c A : ℝ} {M P : ℕ}
variable {ℓ j s i w : ℕ} {C : ℝ}
open Fine (left right goal grid leak)
open Rate (ell)
open Tail.Toss.Root (factor slope occupation)
open Occupancy (multi)
variable {T : ℝ}

theorem induct : Induct.{u} := by
  intro δ hd hu
  obtain ⟨R,hr,build⟩ := setup hd hu
  refine ⟨R,hr,?_⟩
  intro A Z D x ρ y U B d s w i J V T K inst h l price
  induction w using Nat.strong_induction_on generalizing s i J V T with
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
    obtain ⟨lo,hi⟩ := l.good.target h.sc h.lo h.hi h.big wl ls
    have hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1 := fun _ => range ..
    obtain ⟨z,toss⟩ := Tail.Toss.Root.exact_reward hd (by linarith [h.xp] : 2≤x)
      ub lo hi (ell_log x) f hf
    rw [←Tail.Toss.Root.mesh_exact] at toss
    have times := Fine.schedule_eq m z
    obtain ⟨I,fit,large,payment⟩ := pay_size hr h.hl h.xp lb ub has l.copies
    obtain ⟨q,j,g,time,maxq,spec,dr,safe⟩ := build h.xp h.hl lb ub large times
    have gt := (Nat.cast_le.mpr time).trans maxq
    obtain ⟨cost,err,save⟩ := payment g.length gt
    have neg : 1/x^5 ≤ 1/x := one_div_le_one_div_of_le vx
      (le_self_pow₀ xp (by decide : 5 ≠ (0:ℕ)))
    rw [plan.cons dp wl]
    have fee : (4*((m::ns).length:ℝ)+2)*(1/x) = (4*(ns.length:ℝ)+2)*(1/x)+4*(1/x) := by
      rw [List.length_cons,Nat.cast_succ];ring
    change Earn _ _ _ _ _ (value _ _ _ (m::ns) - _)
    rw [fee]
    refine pay (v:=f) (σ:=Flex.σ ρ d s w V) (c:=slope δ) (C:=factor δ) (l:=ell x)
      spec time sz fit cost err fx (by rw [←mul_div_assoc,div_le_iff₀ vx];linarith [h.xp])
      hf ?_ (range ..).2 (by positivity) ?_
    · rw [future]
      exact le_trans (sub_le_sub_left neg _) toss
    intro W N number b len pass close
    have step := advance l.good h.sc hr h.lo h.hi h.big wl h.hl l.up times
      spec.jobs_good gt dr len pass close
    have lt : w-m < w := by unfold m Flex.n;omega
    apply ih (w-m) lt
    refine ⟨step.1,step.2.2,step.2.1,?_,?_,?_,?_,l.le,l.real_size⟩
    · have t := l.time
      rw [plan.cons dp wl,List.length_cons] at t
      unfold m;omega
    · unfold m Flex.n;omega
    · have := l.eq;unfold m Flex.n;omega
    rw [next_credit (show m≤w by unfold m Flex.n;omega)]
    exact (save _ (safe _ time)).trans number

end ThinMatmul.Border.Grow
