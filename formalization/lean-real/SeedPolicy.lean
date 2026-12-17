import ClockRoute

/-! An exchange is inverted by looking up its published rank. The
failure branch agrees even on malformed class lists. -/
set_option autoImplicit false
namespace ThinMatmul.LiveCap.Computed
open PackedHistory
variable {s : ℕ} {b : Batch} {l : List Batch}

def index (a : Active (Fin s) b) (u : List (Fin s)) :=
  ((List.finRange _).find? (fun i : Rank b => decide (a.exchange i = u))).getD
    ⟨0, bin_pos b.fit⟩

theorem branch_lookup (a : Active (Fin s) b) (k : Rank b → Policy (Fin s) l) :
    ((a,fun u => k (index a u)) : Policy (Fin s) (b::l)) = RunClock.branch a k := by
  refine Prod.ext rfl ?_
  funext u
  change k (index a u) = (RunClock.branch a k).2 u
  unfold index
  cases h : (List.finRange _).find? (fun i : Rank b => decide (a.exchange i = u)) with
  | some i =>
    have e := of_decide_eq_true (show decide (a.exchange i = u) = true from List.find?_some (p:=fun j => decide (a.exchange j = u)) h)
    subst u
    exact (RunClock.follow a k i).symm
  | none =>
    have bad : ¬ ∃ i, a.exchange i = u := by
      rintro ⟨i,e⟩
      have z := List.find?_eq_none.mp h i (List.mem_finRange _)
      simp [e] at z
    simp only [RunClock.branch,dite_eq_right bad,Option.getD_none]

def eval : {l : List Batch} → Call s l → Policy (Fin s) l
  | _, .stop => ()
  | _, .fire a k => (a,fun u => eval (k (index a u)))

theorem eval_eq (z : Call s l) : eval z = interpret z := by
  induction z with
  | stop => rfl
  | fire a k ih =>
    rw [eval,interpret]
    exact (branch_lookup a (fun i => eval (k i))).trans (congrArg _ (funext ih))

def routePolicy (a : RunClock.Config) (ps : List Dyadic.Pair) {c : RunClock.Counts}
    (w : RunClock.State s c) := eval (clock a ps w)

theorem route_policy : @RunClock.Config.policy = @routePolicy := by
  funext s a ps c w
  exact ((eval_eq _).trans (clock_ok _ _ w)).symm

end ThinMatmul.LiveCap.Computed
