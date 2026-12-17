import BorderPairRates
import BorderAlign
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ThinMatmul.Border.Paired
open Global Tail Real
variable {r p s : ℕ} {P : Policy ℚ} {m : Tail.Move} {x : Tail.Mark}

def observed (x : Tail.Mark) (m : Tail.Move) (b : Bool) := if x = m.aim then false else b

structure Touch (r p : ℕ) (P : Policy ℚ) (x : Tail.Mark) (m : Tail.Move) : Prop where
  large : 2 ≤ p
  small : p ≤ 2*r
  eq : m.chance (1/2) * ((p:ℝ) + if m.aim = none then 0 else 2) = 1
  clear : P.task [] = none ↔ x = m.aim
  left : (P.tree []).left = if x = m.aim then 1 else 1-m.chance (1/2)
  active : ∀ i, x ≠ m.aim → ((P.tree []).held = i ↔ Dyad.mark (aim x) (aim m.aim) i)
  factor : ∀ (b : Bool) (i : Fin 3), P.factor i b =
    if Dyad.mark (aim x) (aim m.aim) i then (if b then 1 else ((p:ℝ)+1))/p else 1

def Aligned (r : ℕ) : Policy ℚ → Tail.Mark → List Tail.Move → Prop
  | _, _, [] => True
  | P, x, m::l => (∃ p, Touch r p P x m) ∧
      ∀ b : Bool, Aligned r (P.child (observed x m b)) (if b then m.aim else x) l

theorem inject : Function.Injective aim := by
  intro x y
  revert x y
  decide

theorem contact {t : Dyad.Track s} {j : Fin 3} {v : List Bool}
    (k : v.length < s) (at_x : t.out j v = aim x)
    (h : RightStep t r v.length m) :
    Touch r (t.p v.length) (((t.run j).policy ℚ).prefixAt v) x m := by
  let S := t.run j
  have same : S.target v.length = aim m.aim := h.target
  have old : S.output v = aim x := at_x
  have leg : S.leg v = remaining (aim m.aim) (aim x) := by rw [Series.leg,same,old]
  have prob : S.chance v = 1-m.chance (1/2) := congrArg (1-·) h.prob
  let T := S.policy ℚ
  have eq : (T.prefixAt v).task [] = none ↔ x = m.aim := by
    rw [Policy.prefix_task,List.append_nil]
    simp [T,Series.policy,k,same,old,inject.eq_iff,eq_comm]
  refine ⟨t.width _ k,h.cap,h.inv,eq,?_,?_,?_⟩
  · change ((T.prefixAt v).tree []).left = _
    rw [Policy.prefix_tree,List.append_nil]
    change (S.tree v).left = _
    by_cases e : x = m.aim <;>
      simp [Series.tree,same,old,prob,inject.eq_iff,eq_comm,e]
  · intro i ne
    change ((T.prefixAt v).tree []).held = i ↔ _
    rw [Policy.prefix_tree,List.append_nil]
    change (S.tree v).held = i ↔ _
    rw [S.leg_eq,leg]
    exact Dyad.marked i (inject.ne ne)
  intro b i
  by_cases e : x = m.aim
  · change (T.prefixAt v).factor i b = _
    simp [Policy.factor,Policy.multiple,Policy.width,eq.mpr e,e,Dyad.mark]
  have n : S.target v.length ≠ S.output v := by
    rw [same,old];exact inject.ne (Ne.symm e)
  have rule := S.factor_eq v k n b i
  rw [leg] at rule
  change ((S.policy ℚ).prefixAt v).factor i b =
    if Dyad.mark (aim x) (aim m.aim) i then (if b then 1 else ((S.p v.length:ℝ)+1))/S.p v.length else 1
  rw [rule]
  simp only [eq_comm (a:=i) (b:=remaining (aim m.aim) (aim x)),Dyad.marked i (inject.ne e)]
  cases b <;> simp

theorem synced {t : Dyad.Track s} {c : List Tail.Move} (h : Global.Matches t r c)
    (j : Fin 3) (start : aim x = j) :
    Aligned r ((t.run j).policy ℚ) x c := by
  have aux (l : List Tail.Move) (v : List Bool) (x : Tail.Mark)
      (len : v.length+l.length=s) (at_x : t.out j v = aim x)
      (prop : ∀ k (hk : k < l.length), RightStep t r (v.length+k) l[k]) :
      Aligned r (((t.run j).policy ℚ).prefixAt v) x l := by
    induction l generalizing v x with
    | nil => trivial
    | cons a l ih =>
      rw [List.length_cons] at len
      rw [Aligned]
      refine ⟨⟨_,contact (by omega) at_x (prop 0 (by simp))⟩,?_⟩
      intro b
      have id (P : Policy ℚ) (v : List Bool) (b : Bool) :
          P.prefixAt (v++[b]) = (P.prefixAt v).child b := by
        induction v generalizing P with
        | nil => rfl
        | cons u v h => exact h (P.child u)
      rw [← id]
      refine ih _ _ (by simp;omega) ?_ ?_
      · rw [t.next j v (by omega),at_x,show t.y v.length = aim a.aim from (prop 0 (by simp)).target]
        by_cases e : x=a.aim <;> cases b <;> simp [observed,e]
      intro k hk
      have hit := prop (k+1) (by simp [hk])
      rw [List.length_append,List.length_singleton,add_right_comm,add_assoc]
      exact hit
  exact aux c [] _ (by simpa using h.length.symm) (by rw [t.begin,start]) (by simpa using h.step)

end ThinMatmul.Border.Paired
