import GroupRefreshPair
import LateChunks
/-! The row and contraction gains add to the exact duration on
every paired history, with no restriction on the dyadic mesh. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace ThinMatmul.Border.Paired
open Real
open Tail (Mark Jobs moves)
open RealScores (logarithm)
noncomputable section

theorem sum_scores (a : Jobs) (w : List Bool) (len : w.length=(moves a).length) (x : Mark) :
    Tail.score (some true) (moves a) x w + Tail.score (some false) (moves a) x w =
      ThinMatmul.Gains.duration logarithm (a.map Prod.fst) := by
  induction a using List.reverseRecOn generalizing x w with
  | nil => simp [moves,Tail.score,ThinMatmul.Gains.duration]
  | append_singleton l u ih =>
    obtain ⟨t,j⟩ := u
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
        have pair : Tail.reward j t (some true) y + Tail.reward j t (some false) y =
            Tail.time t := by
          cases j <;> simp [Tail.reward] <;> split <;> simp
        have sum := ih w tail v
        simp only [ThinMatmul.Gains.duration,List.map_append,List.map_cons,List.map_nil,
          List.sum_append,List.sum_cons,List.sum_nil,add_zero] at sum ⊢
        change 0+(Tail.reward j t (some true) y+Tail.score (some true) (moves l) v w)+
          (0+(Tail.reward j t (some false) y+Tail.score (some false) (moves l) v w)) =
          _ + Tail.time t
        rw [←sum,←pair]
        ring

end
end ThinMatmul.Border.Paired
