import BorderActual
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace ThinMatmul.Border.Dyad
open Refresh Real
open scoped Classical
variable {r ℓ B P : ℕ} {groups : List ℕ} {z : Fin 3 → ℝ} {C : ℝ}
variable {H : ℕ → Box} {V W : Box} {l : Script}

theorem out_join (o : Fin 3) (l u : Script) (b w : List Bool) (len : b.length = l.length) :
    output o (l++u) (b++w) = output (output o l b) u w := by
  induction l generalizing o b with
  | nil =>
    have e : b=[] := by simpa using len
    subst b
    simp [output]
  | cons h l ih =>
    rcases h with ⟨p,y⟩
    cases b with
    | nil => simp at len
    | cons a b => exact ih _ _ (Nat.succ.inj len)

theorem score_join (i o : Fin 3) (l u : Script) (b w : List Bool) (len : b.length = l.length) :
    score i o (l++u) (b++w) = score i o l b + score i (output o l b) u w := by
  induction l generalizing o b with
  | nil =>
    have e : b=[] := by simpa using len
    subst b
    simp [output,score]
  | cons h l ih =>
    rcases h with ⟨p,y⟩
    cases b with
    | nil => simp at len
    | cons a b =>
      rw [List.cons_append,List.cons_append,score,score,output,ih _ _ (Nat.succ.inj len),add_assoc]

theorem head_add {α : Type} (l : List α) (a b : ℕ) :
    l.take (a+b) = l.take a ++ (l.drop a).take b := by
  induction a generalizing l with
  | zero => simp
  | succ a ih =>
    cases l with
    | nil => simp
    | cons x l => simp [Nat.succ_add,ih]
   
theorem Budget.admits (a : Budget r ℓ groups z C H V W B P)
    (o : Fin 3) (w : List Bool) (len : w.length = l.length)
    (length : l.length = groups.sum*r) (ok : Success z C r ℓ groups o l w) (pre js : List ℕ)
    (split : groups = pre++js) :
    accept r ℓ z C H W js pre.length
      (output o (l.take (pre.sum*r)) (w.take (pre.sum*r)))
      (logs V+(fun i => score i o (l.take (pre.sum*r)) (w.take (pre.sum*r))))
      (l.drop (pre.sum*r)) (w.drop (pre.sum*r)) := by
  induction js generalizing pre with
  | nil =>
    rw [List.append_nil] at split
    subst pre
    rw [accept]
    intro i
    have suff := a.exit i
    have large := (abs_le.mp (ok.last i)).1
    have e : l.length = groups.sum*r := length
    simpa only [List.take_of_length_le (le_of_eq e),
      List.take_of_length_le (le_of_eq (len.trans e)),Pi.add_apply,logs] using
      suff.trans (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (show logb 2 (V i)+targetGain z i*groups.sum-C-2*groups.length ≤
          logb 2 (V i)+score i o l w-2*groups.length by linarith))
  | cons j js ih =>
    rw [accept]
    refine ⟨?_,ok.block pre js j split,?_⟩
    · intro i
      have h := a.entry pre js j split i
      rw [Nat.cast_pow,Pi.add_apply,logs]
      refine h.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      linarith only [ok.initial pre (j::js) split i]
    have m : groups = (pre++[j])++js := by simpa using split
    have q := ih (pre++[j]) m
    rw [List.length_append,List.sum_append,List.sum_singleton,Nat.add_mul,head_add,
      head_add w] at q
    have eqlen : (w.take (pre.sum*r)).length = (l.take (pre.sum*r)).length := by simp [len]
    rw [List.drop_drop,List.drop_drop]
    rw [out_join _ _ _ _ _ eqlen] at q
    have e : (fun i => score i o (l.take (pre.sum*r) ++ (l.drop (pre.sum*r)).take (j*r))
        (w.take (pre.sum*r) ++ (w.drop (pre.sum*r)).take (j*r))) =
        (fun i => score i o (l.take (pre.sum*r)) (w.take (pre.sum*r))) +
        fun i => score i (output o (l.take (pre.sum*r)) (w.take (pre.sum*r)))
          ((l.drop (pre.sum*r)).take (j*r)) ((w.drop (pre.sum*r)).take (j*r)) :=
      funext fun i => score_join i _ _ _ _ _ eqlen
    rw [e,← add_assoc] at q
    exact q
end ThinMatmul.Border.Dyad
