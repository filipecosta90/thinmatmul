import BorderPairClosed
import BorderPrefix
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace ThinMatmul.Border.Paired
open Real Global Tail
variable {r p s : ℕ} {P : Policy ℚ} {x : Tail.Mark} {c : List Tail.Move}

theorem Aligned.details (h : Aligned r P x c) (w : List Bool) (live : w ∈ P.paths c.length)
    (i : Fin 3) :
    0 < P.tree.mass i w ∧
    logb 2 (P.ideal i w) - logb 2 (P.tree.mass i w) = bits i x c w ∧
    ∀ z, z <+: w → -logb 2 (P.ideal i z) ≤ w.count true * toll r := by
  induction c generalizing x P w with
  | nil =>
    simp [Policy.paths] at live
    subst w
    simp [Tree.mass,Policy.ideal,bits]
  | cons m c ih =>
    cases w with
    | nil => have := P.lengths _ _ live;simp at this
    | cons b w =>
      rw [Aligned] at h
      obtain ⟨⟨p,e⟩,next⟩ := h
      obtain ⟨ok,live⟩ := P.split_path c.length b w live
      have obs : observed x m b = b := by
        unfold observed
        split
        · next t => exact (ok (e.clear.mpr t)).symm
        · rfl
      have step := next b
      rw [obs] at step
      obtain ⟨t,sub,lower⟩ := ih step w live
      obtain ⟨q,head⟩ := e.paid b ok i
      rw [Tree.mass,Policy.ideal,bits]
      refine ⟨mul_pos q t,?_,?_⟩
      · change logb 2 _ - logb 2 (_*(P.child b).tree.mass i w) = _
        rw [logb_mul (P.factor_pos i b).ne' ((P.child b).ideal_pos i w).ne',logb_mul q.ne' t.ne']
        linarith only [head,sub]
      intro z hz
      cases z with
      | nil =>
        simp only [Policy.ideal,logb_one,neg_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (toll_nonneg _)
      | cons a z =>
        obtain ⟨tail,ha⟩ := hz
        rw [List.cons_append,List.cons.injEq] at ha
        have g := lower z ⟨tail,ha.2⟩
        rw [ha.1,Policy.ideal,logb_mul (P.factor_pos i b).ne' ((P.child b).ideal_pos i z).ne']
        have cc := e.cost b i
        cases b <;> simp at cc ⊢ <;> linarith only [cc,g]

theorem exit {t : Dyad.Track s} {c : List Tail.Move} (h : Global.Matches t r c)
    (w : List Bool) (len : w.length = c.length) (x : Tail.Mark) :
    t.out (aim x) w = aim (finishAt x c w) := by
  have aux (l : List Tail.Move) (v : List Bool) (y : Tail.Mark)
      (len : v.length+l.length=s) (at_x : t.out (aim x) v = aim y)
      (prop : ∀ k (hk : k < l.length), Global.RightStep t r (v.length+k) l[k])
      (w : List Bool) (eq : w.length = l.length) :
      t.out (aim x) (v++w) = aim (finishAt y l w) := by
    induction l generalizing v y w with
    | nil =>
      have hi : w=[] := by simpa using eq
      subst w
      simpa [finishAt] using at_x
    | cons a l ih =>
      cases w with
      | nil => simp at eq
      | cons b w =>
        rw [List.length_cons] at len
        rw [finishAt,show b::w = [b]++w from rfl,← List.append_assoc]
        refine ih _ _ (by simp;omega) ?_ ?_ w (Nat.succ.inj eq)
        · rw [t.next _ v (by omega),at_x,show t.y v.length = aim a.aim from (prop 0 (by simp)).target]
          cases b <;> rfl
        intro k hk
        have hit := prop (k+1) (by simp [hk])
        rw [List.length_append,List.length_singleton,add_right_comm,add_assoc]
        exact hit
  exact aux c [] x (by simpa using h.length.symm) (t.begin _) (by simpa using h.step) w len

end ThinMatmul.Border.Paired
