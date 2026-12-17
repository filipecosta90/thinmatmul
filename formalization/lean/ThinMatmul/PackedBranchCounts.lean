import ThinMatmul.PackedBranchPool

/-!
# Counts of the actual ranked branch

For each history evaluate the layout policy on the successive
exchange sets. Its active labels give the prototype counts on
every pair, even when earlier choices change the active positions.
-/
namespace ThinMatmul.PackedBranch
open ThinMatmul.PackedHistory (History Policy Rank Active)
open ThinMatmul.PackedPool (Same word)
variable {s : Nat} {F G : Shapes s} {j : Job} {l : List Job}

namespace Plan

@[simp] theorem policy_fork (a : Layout s j) (tail : ∀ h, Plan s l (a.next h) G)
    (i : Rank j.batch) :
    ((fork a tail).policy).2 (a.active.exchange i) = (tail i).policy := by
  have ok : ∃ h, a.active.exchange h = a.active.exchange i := ⟨i,rfl⟩
  simp only [policy,dite_eq_left ok]
  rw [a.active.injective ok.choose_spec]

@[simp] theorem policy_sort (a : Layout s j) (tail : Plan s l a.finish G)
    (i : Rank j.batch) :
    ((sort a tail).policy).2 (a.active.exchange i) = tail.policy := rfl

end Plan

def recorded (s : Nat) : (l : List Job) → Policy (Fin s) (l.map Job.batch) →
    History (l.map Job.batch) → Fin 3 → PackedPool.History
  | [],_,_,_ => []
  | j::l,(a,P),(h,x),i =>
      (if i = j.batch.held then word j.p (a.labels h) else []) ++
        recorded s l (P (a.exchange h)) x i

theorem recorded_same (l : List Job) (P : Policy (Fin s) (l.map Job.batch))
    (x : History (l.map Job.batch)) (i : Fin 3) :
    Same (events l i) (recorded s l P x i) := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons j l ih =>
    obtain ⟨a,P⟩ := P
    obtain ⟨h,x⟩ := x
    apply Same.append _ (ih (P (a.exchange h)) x)
    by_cases e : i = j.batch.held
    · simp only [Job.events,e,ite_true]
      exact PackedPool.same_exchanges j.p (prototype_spec _).1 (a.labels_binary h)
        ((prototype_spec _).2.2.1.trans (exchange_count a h).symm)
    · simp only [Job.events,e,ite_false]
      exact fun _ _ => rfl

theorem Plan.actual_counts (P : Plan s l F G) (x : History (l.map Job.batch)) (i : Fin 3) :
    Same (events l i) (recorded s l P.policy x i) := recorded_same l _ _ _

end ThinMatmul.PackedBranch
