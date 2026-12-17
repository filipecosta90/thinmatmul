import SectionThreeHalfSpace
import SectionThreeHalfChance

/-! A successful continuation funds every local grid on its prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
noncomputable section
namespace ThinMatmul.Border.Grow.Half
open Real Paired
open Fine (pow grid leak band)
open Tail.Toss.Root (factor slope Pass occupation)
open Rate (ell)
open scoped Classical

theorem Budget.prepare {x δ R ρ σ : ℝ} {n d q T I : ℕ} {V : Box} {v : ℝ → ℝ} {a : Tail.Jobs}
    (h : Budget x δ R n d q T) (init : Fine.Seed V ρ d (2*d) (Flex.c δ))
    (hi : pow ((n:ℝ)/2) ≤ I) (hf : ∀ t, 0 ≤ v t ∧ v t ≤ 1)
    (step : a.map Prod.fst = Dyadic.times ℝ (Tail.Toss.wide n)) :
    ∃ g : Chunks, Groups (band n) 1 (2^n) g ∧ code g = Tail.moves a ∧ g.length ≤ q ∧
      (∀ z ∈ a, 0<z.1 ∧ 2*z.1≤1) ∧ ((g.length:ℝ)*(14*Grid.loss (grid (ell x)))≤1/2) ∧
      Ready (grid (ell x)) (Fine.bound (ell x)) (band n) I q (Fine.cutoff (ell x))
        (leak (ell x)) V [] 0 g (fun b => v (occupation a b)*
          Tail.hit (Pass n σ (slope δ) (factor δ) (ell x) a) b) := by
  have size : n+0+1 ≤ 2^(ell x)*(0+1) := by
    have t := ell_lower (show 0≤x by linarith [h.base])
    exact_mod_cast (show (n:ℝ)+0+1 ≤ (2:ℝ)^(ell x)*(0+1) by linarith [h.size])
  have hl : 0 < ell x := by have := h.hi;omega
  let l := firstGroups (ell x) T 0 n
  have len := first_length hl h.tp size
  obtain ⟨g,plan,eq,clock,localInfo⟩ :=
    Half.split (l:=l) (s:=0) (T:=T) (ell x) step le_rfl (first_cost hl h.tp 0 n)
  have time : g.length ≤ q := clock.le.trans (len.trans h.bound.le)
  have good : ∀ z ∈ a, 0<z.1 ∧ 2*z.1≤1 := by
    intro z hz
    have e := last_mem hz
    rw [← eq,code,List.mem_flatMap] at e
    obtain ⟨b,hb,mem⟩ := e
    exact moves_good (plan.good b hb) mem
  refine ⟨g,plan,eq,time,good,h.losses time,?_⟩
  intro p b j t split
  obtain ⟨len,lo,u,z,job,word,e,duration,top,cost⟩ := localInfo p b j t split
  let win := Pass n σ (slope δ) (factor δ) (ell x) a
  let f := fun w => v (occupation a w)*Tail.hit win w
  have cap (w) : f w ≤ 1 := by
    change v _ * (if win w then 1 else 0) ≤ 1
    split
    · rw [mul_one];exact (hf _).2
    rw [mul_zero];exact zero_le_one
  have safe : ∀ z ∈ code ((b,j)::t), Tail.Good (1/2) z := by
    intro i hi
    apply probabilities good
    rw [← eq,split,code,List.flatMap_append]
    exact List.mem_append_right _ hi
  refine ⟨_,(h.local_spec cost top lo).cell hi len,?_,?_⟩
  · intro w
    exact (wins (gs:=t) (w:=w) (fun i hi => safe i
      (by rw [code,List.flatMap_cons];exact List.mem_append_right _ hi)) cap).1
  intro w lw W close pos
  obtain ⟨y,_,ok⟩ := (wins (gs:=(b,j)::t) (w:=w) safe cap).2 pos
  have pass : win (w++y) := by
    by_contra no
    change 0 < v _ * (if win (w++y) then 1 else 0) at ok
    rw [ite_eq_right no,mul_zero] at ok
    exact lt_irrefl _ ok
  rw [List.nil_append,word] at lw
  rw [List.nil_append,word,Nat.zero_add] at close
  have early : p.length ≤ q := by rw [split,List.length_append] at time;omega
  refine h.fund init lo cost top early (h.losses early) close ?_ (past_bound step good job lw)
  have threshold (i : Tail.Mark) :
      slope δ*e - factor δ*ell x ≤ scores u w (Global.rewardLeg i) := by
    have ok := pass.prefix u z job i
    rw [duration,Half.ignore i u w y lw] at ok
    unfold scores
    rw [bits_score u (fun t ht => good t (by rw [job];exact List.mem_append_right _ ht)) w lw i none]
    exact ok
  intro i
  fin_cases i
  · exact threshold none
  · exact threshold (some true)
  · exact threshold (some false)

end ThinMatmul.Border.Grow.Half
end
