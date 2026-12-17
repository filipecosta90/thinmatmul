import GroupRefreshAtoms
import Mathlib.Data.List.Induction

/-! Telescoping of the individual step payments along an actual paired
schedule. Jobs are stored backwards, so append a job when prepending
its two physical moves. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ThinMatmul.Border.Paired
open Real
open Tail (Mark Jobs moves)

theorem moves_end (l : Jobs) (t : ℝ) (j : Bool) :
    moves (l++[(t,j)])=Tail.first t::Tail.last j t::moves l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨u,b⟩ := a
    rw [List.cons_append,moves,ih,moves]
    rfl

theorem pay_trace (jobs : Jobs) (good : ∀ t∈jobs, 0<t.1 ∧ 2*t.1≤1)
    (w : List Bool) (len : w.length=(moves jobs).length) (i x : Mark) :
    bits (Global.rewardLeg i) x (moves jobs) w=Tail.score i (moves jobs) x w/log 2 ∧
      0≤bits (Global.rewardLeg i) x (moves jobs) w ∧
      bits (Global.rewardLeg i) x (moves jobs) w≤4*(jobs.map Prod.fst).sum := by
  induction jobs using List.reverseRecOn generalizing x w with
  | nil => simp [moves,bits,Tail.score]
  | append_singleton l u ih =>
    obtain ⟨t,j⟩ := u
    have e : 0<t ∧ 2*t≤1 := good (t,j) (by simp)
    have rest := ih (fun a h => good a (List.mem_append_left _ h))
    rw [moves_end] at len ⊢
    cases w with
    | nil => simp at len
    | cons a w =>
      cases w with
      | nil => simp at len
      | cons b w =>
        have tail : w.length=(moves l).length := Nat.succ.inj (Nat.succ.inj len)
        let y := if a then none else x
        let v := if b then some j else y
        obtain ⟨eq,lo,hi⟩ := rest w tail v
        have gain := paired_award e.1 e.2 j a b i x
        have limit := paired_limit e.1 e.2 j i y
        let p := pay (Global.rewardLeg i) x (Tail.first t) a
        let q := pay (Global.rewardLeg i) y (Tail.last j t) b
        let z := bits (Global.rewardLeg i) v (moves l) w
        change p+q=Tail.reward j t i y/log 2 at gain
        change p+(q+z)=(0+(Tail.reward j t i y+Tail.score i (moves l) v w))/log 2 ∧
          0≤p+(q+z) ∧ p+(q+z)≤_
        rw [← add_assoc,gain]
        simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
          List.sum_nil,add_zero,zero_add]
        refine ⟨?_,add_nonneg limit.1 lo,?_⟩
        · rw [add_div,← eq]
        change Tail.reward j t i y/log 2+bits (Global.rewardLeg i) v (moves l) w≤
          4*((l.map Prod.fst).sum+t)
        linarith only [limit.2,hi]

theorem bits_score (jobs : Jobs) (good : ∀ t∈jobs, 0<t.1 ∧ 2*t.1≤1)
    (w : List Bool) (len : w.length=(moves jobs).length) (i x : Mark) :
    bits (Global.rewardLeg i) x (moves jobs) w=Tail.score i (moves jobs) x w/log 2 :=
  (pay_trace jobs good w len i x).1

theorem bits_bound (jobs : Jobs) (good : ∀ t∈jobs, 0<t.1 ∧ 2*t.1≤1)
    (w : List Bool) (len : w.length=(moves jobs).length) (i : Fin 3) (x : Mark) :
    0≤bits i x (moves jobs) w ∧ bits i x (moves jobs) w≤4*(jobs.map Prod.fst).sum := by
  fin_cases i
  · exact (pay_trace jobs good w len none x).2
  · exact (pay_trace jobs good w len (some true) x).2
  exact (pay_trace jobs good w len (some false) x).2

end ThinMatmul.Border.Paired
