import BorderSync
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace ThinMatmul.Border.Dyad
open Refresh Real
variable {r : ℕ} {P : Policy ℚ} {x y : Fin 3} {l : Script} {p : ℝ}

theorem Matches.branch (m : Matches r P x y p) (b : Bool) (ok : P.task [] = none → b = false)
    (i : Fin 3) :
    (P.tree []).chance b i = if mark x y i then (if b then p else 1-p) else 1 := by
  by_cases e : x=y
  · rw [ok (m.clear.mpr e)]
    simp [Node.chance,m.left,e,mark]
  simp [Node.chance,m.left,e,eq_comm (a:=i) (b:=(P.tree []).held),m.active i e]

theorem Matches.paid (m : Matches r P x y p) (b : Bool) (ok : P.task [] = none → b = false)
    (i : Fin 3) :
    0 < (P.tree []).chance b i ∧
    logb 2 (P.factor i b) - logb 2 ((P.tree []).chance b i) =
      if mark x y i then (if b then 1 else 2)*(-logb 2 (1-p)) else 0 := by
  have pos := m.positive
  have q : 0 < 1-p := by linarith [m.small]
  rw [m.branch b ok i,m.factor]
  by_cases e : mark x y i
  · rw [ite_eq_left e,ite_eq_left e,ite_eq_left e]
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · exact ⟨q,by rw [one_div,logb_inv];ring⟩
    · exact ⟨pos,by rw [logb_div pos.ne' q.ne'];ring⟩
  simp [e]

theorem Sync.score_eq (h : Sync r P x l) (w : List Bool) (live : w ∈ P.paths l.length)
    (i : Fin 3) :
    0 < P.tree.mass i w ∧
    logb 2 (P.ideal i w) - logb 2 (P.tree.mass i w) = score i x l w := by
  induction l generalizing x P w with
  | nil =>
    simp [Policy.paths] at live
    simp [live,Tree.mass,Policy.ideal,score]
  | cons a l ih =>
    rcases a with ⟨p,y⟩
    cases w with
    | nil => have := P.lengths _ _ live;simp at this
    | cons b w =>
      rw [Sync] at h
      obtain ⟨ok,live⟩ := P.split_path l.length b w live
      have obs : observes x y b = b := by
        unfold observes
        split
        · next e => exact (ok (h.1.clear.mpr e)).symm
        · rfl
      have step := h.2 b
      rw [obs] at step
      obtain ⟨t,sub⟩ := ih step w live
      obtain ⟨q,head⟩ := h.1.paid b ok i
      rw [Tree.mass,Policy.ideal,score]
      change 0 < _*(P.child b).tree.mass i w ∧
        logb 2 _ - logb 2 (_*(P.child b).tree.mass i w) = _
      rw [logb_mul (P.factor_pos i b).ne' ((P.child b).ideal_pos i w).ne',logb_mul q.ne' t.ne']
      exact ⟨mul_pos q t,by unfold mark at head;rw [← head,← sub];ring⟩

end ThinMatmul.Border.Dyad
