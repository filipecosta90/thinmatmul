import BorderPairPath
import GroupRefreshRare
import GroupRefreshPair
import GroupRefreshEvolve
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ThinMatmul.Border.Paired
open Real Global Tail
variable {r J : ℕ} {a : Jobs} {c : List Tail.Move} {t : Dyad.Track (moves a).length}

def keep (J : ℕ) (w : List Bool) := decide (w.count true ≤ 4*J)

private theorem run_id (l : List Tail.Move) (f g : Tail.Test)
    (h : ∀ w : List Bool, w.length = l.length → f w = g w) :
    run (1/2) l f = run (1/2) l g := by
  induction l generalizing f g with
  | nil => exact h [] rfl
  | cons m l ih =>
    rw [run,run,ih (fun w => f (false::w)) (fun w => g (false::w))
      (fun w hw => h _ (by simp [hw])),ih (fun w => f (true::w)) (fun w => g (true::w))
      (fun w hw => h _ (by simp [hw]))]

structure UnitLaw (r J : ℕ) (a : Jobs) (t : Dyad.Track (moves a).length) : Prop where
  valid : Global.Matches t r (moves a)
  good : ∀ d ∈ a, 0 < d.1 ∧ 2*d.1 ≤ 1
  small : (a.map Prod.fst).sum ≤ J

namespace UnitLaw
variable (h : UnitLaw r J a t)
include h

theorem read (o : Fin 3) :
    Aligned r ((t.run o).policy ℚ) (view o) (moves a) :=
  synced h.valid _ (aim_view o)

theorem law (M : Model) :
    M.next t.run = evolve M (moves a) := by
  funext f
  apply congrArg M
  funext o x
  let g := fun b => f ((t.run o).output b) (x + (t.run o).score b)
  refine ((h.read o).expect g).trans (run_id _ _ _ ?_)
  intro w hw
  have live := (h.read o).live w hw
  have eq := exit h.valid _ (((t.run o).policy ℚ).lengths _ _ live) (view o)
  rw [aim_view,erase_exit] at eq
  have d : (t.run o).score (erase (view o) (moves a) w) =
      fun k => bits k (view o) (moves a) w :=
    funext (fun i => ((h.read o).details _ live i).2.1.trans (erase_bits ..))
  change f (t.out o _) (x+_) = _
  rw [eq,d]

theorem mass (o : Fin 3) :
    1-(2:ℝ)^(-(J:ℝ)) ≤
      totalWeight ((t.run o).selected (keep J)) (t.run o).prob := by
  let g := fun w => if keep J w then (1:ℝ) else 0
  have m := (h.read o).expect g
  rw [Series.selected,totalWeight.filter]
  refine le_trans ?_ (le_of_eq (m.symm.trans ?_))
  · refine (rare h.good h.small).trans (Tail.mono (paired_mass h.good).1 ?_)
    intro w
    split
    · next e =>
      have k := (erase_count (view o) (moves a) w).trans e
      simp [g,keep,k]
    unfold g
    split <;> norm_num
  exact totalWeight.eq _ (fun b _ => by
    change (t.run o).prob b * g b = _
    simp [g,mul_ite])

theorem values (o : Fin 3) (w : List Bool)
    (hw : w ∈ (t.run o).selected (keep J)) (i : Fin 3) :
    0 ≤ (t.run o).score w i ∧ (t.run o).score w i ≤ 4*J ∧
    0 < (t.run o).tree.mass i w ∧
    -logb 2 ((t.run o).tree.mass i w) ≤ 4*J*(1+toll r) ∧
    ∀ b, b <+: w → -logb 2 ((t.run o).growth i b) ≤ 4*J*(1+toll r) := by
  obtain ⟨hw,kept⟩ := List.mem_filter.mp hw
  obtain ⟨pos,e,low⟩ := (h.read o).details w hw i
  have len := ((t.run o).policy ℚ).lengths _ _ hw
  have hn : (w.count true:ℝ) ≤ 4*J := by
    exact_mod_cast (show w.count true ≤ 4*J from of_decide_eq_true kept)
  have l (b) (hb : b <+: w) : -logb 2 ((t.run o).growth i b) ≤ 4*J*toll r :=
    (low b hb).trans (mul_le_mul_of_nonneg_right hn (toll_nonneg _))
  obtain ⟨s,u⟩ := bits_bound a h.good w len i (view o)
  have hi := u.trans (mul_le_mul_of_nonneg_left h.small (by norm_num : (0:ℝ) ≤ 4))
  change (t.run o).score w i = _ at e
  refine ⟨e.symm ▸ s,e.symm ▸ hi,pos,?_,?_⟩
  · have v := l w ⟨[],by simp⟩
    unfold Series.score at e
    linarith only [hi,e,v]
  intro b hb
  linarith only [l b hb,Nat.cast_nonneg (α:=ℝ) J]

end UnitLaw
end ThinMatmul.Border.Paired
