import TossRootPass

/-! Scores of a prefix agree with the scores of its own coin experiment
even though later tosses of the full word are still present. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
namespace ThinMatmul.Border.Tail.Toss.Root
open Real
open Occupancy (duration occupy)
open Gains (A B)
noncomputable section
variable {δ σ x t c C L : ℝ} {n k : ℕ} {ts : List ℝ} {a b : Jobs} {w : List Bool}


theorem score_take (l : List Move) (b : Mark) (w : List Bool) (i : Mark) :
    score i l b (w.take l.length) = score i l b w := by
  induction l generalizing b w with
  | nil => rfl
  | cons t ts ih =>
    cases w with
    | nil => rfl
    | cons p w =>
      simp only [List.length_cons,List.take_succ_cons,score,ih]

theorem sum_long (hw : (moves a).length ≤ w.length) :
    bits a w (some true) + bits a w (some false) = length (a.map Prod.fst) := by
  have e := Paired.sum_scores a (w.take (moves a).length)
    (by rw [List.length_take,min_eq_left hw]) none
  rw [score_take,score_take] at e
  rw [bits,bits,← add_div,e]
  unfold length ThinMatmul.Gains.duration
  generalize a.map Prod.fst = l
  clear e
  induction l with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,add_div,ih]
    rfl

theorem move_count (a : Jobs) : (moves a).length=2*a.length := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    cases p
    simp only [moves,List.length_append,List.length_cons,List.length_nil,ih]
    omega

theorem slice_time (b d : Jobs) (ha : (d++b).map Prod.fst = ts.reverse) :
    slice b.length (d++b) = b ∧ b.length ≤ ts.length ∧
      length (ts.take b.length) = length (b.map Prod.fst) := by
  have e := congrArg List.reverse ha
  rw [List.map_append,List.reverse_append,List.reverse_reverse] at e
  subst ts
  simp [slice,length]

theorem pass_of_calm (h : Fine σ n ts) (hd : 0<δ) (lo : δ≤σ) (hi : σ≤1-δ)
    (hl : 0≤L) (ha : a.map Prod.fst = ts.reverse) (hw : w.length=(moves a).length)
    (ok : ∀ k < ts.length+1,
      Calm σ L (length (ts.take k)) (observe (slice k a) none w)) :
    Pass n σ (slope δ) (factor δ) L a w := by
  have e : a.length=ts.length := by simpa using congrArg List.length ha
  have entire : slice ts.length a = a := by
    rw [slice,List.take_of_length_le (by simp [e]),List.reverse_reverse]
  have last := ok ts.length (Nat.lt_succ_self _)
  rw [List.take_length,h.len,entire] at last
  refine ⟨?_,last.close hd lo hi,last.corrected.trans
    (mul_le_mul_of_nonneg_right (factor_ge hd lo hi) hl),?_⟩
  · rw [sum_long hw.ge,ha]
    simpa [length] using h.len
  intro b d u i
  subst a
  obtain ⟨eq,len,clk⟩ := slice_time b d ha
  have calm := ok b.length (Nat.lt_succ_of_le len)
  have pos := length_nn (ts:=ts.take b.length) (fun t ht => h.legal t (List.mem_of_mem_take ht))
  rw [eq,clk] at calm
  rw [clk] at pos
  have v := calm.growth hd lo hi pos hl
  rcases i with _|(_|_)
  · exact v.1
  · exact v.2.1
  have enough : (moves b).length ≤ w.length := by
    simp only [hw,move_count,List.length_append]
    omega
  rw [show bits b w (some true) = length (b.map Prod.fst) - bits b w (some false) from
    eq_sub_of_add_eq (sum_long enough)]
  exact v.2.2

end
end ThinMatmul.Border.Tail.Toss.Root
