import ClockAddress

/-! A ranked clock carries the next call as a function of its genuine
branch rank. Its interpretation also accounts for malformed exchange
lists, but the constructor does not invoke that interpretation. -/
set_option maxHeartbeats 80000
set_option maxRecDepth 4200
namespace ThinMatmul.LiveCap.Computed
open MultiState PackedBranch PackedHistory ClockPlan
open RunClock (State Counts)
open ThinMatmul.Dyadic (Pair)
variable {I J : Type} {s n : ℕ} {F G : Shapes s} {j : Job} {jobs : List Job}


inductive Call (s : ℕ) : List Batch → Type
  | stop : Call s []
  | fire {b : Batch} {l : List Batch}
      (a : Active (Fin s) b) (k : Rank b → Call s l) : Call s (b::l)

noncomputable def interpret : {l : List Batch} → Call s l → Policy (Fin s) l
  | _, .stop => ()
  | _, .fire a k => RunClock.branch a fun i => interpret (k i)

def blank : (l : List Batch) → History l
  | [] => ()
  | b::l => (⟨0,bin_pos b.fit⟩,blank l)

def Certified (jobs : List Job) (F G : Shapes s) (d : Call s (jobs.map Job.batch)) :=
  {p : Plan s jobs F G // Stable p ∧ p.policy = interpret d}

def stub (F G : Shapes s)
    (valid : ∀ w, Replay G [] F (interpret .stop) w) : Certified [] F G .stop := by
  let v := rootOrder F G (valid ())
  exact ⟨.done v.index v.perm v.exact,trivial,rfl⟩

def extend (j : Job) (l : List Job) (F G : Shapes s) (a : Active (Fin s) j.batch)
    (k : Rank j.batch → Call s (l.map Job.batch))
    (valid : ∀ w, Replay G (j::l) F (interpret (.fire a k)) w)
    (next : ∀ (U : Shapes s) (d : Call s (l.map Job.batch)),
      (∀ w, Replay G l U (interpret d) w) → Certified l U G d) :
    Certified (j::l) F G (.fire a k) := by
  have fit : ∀ i ∈ a.roots, F i = parentAt j := (valid (blank _)).1
  let u := layout j a F fit
  have eq := u.property.1
  have start := u.property.2
  have t (i : Rank j.batch) (w : History (l.map Job.batch)) :
      Replay G l (u.val.next i) (interpret (k i)) w := by
    have h := (valid (i,w)).2
    change Replay G l (ClockPlan.advance j F a.roots (a.exchange i))
      ((RunClock.branch a (fun i => interpret (k i))).2 (a.exchange i)) w at h
    rw [RunClock.follow] at h
    have e : ClockPlan.advance j F a.roots (a.exchange i) = u.val.next i :=
      (congrArg₂ (fun H (x : Active (Fin s) j.batch) => ClockPlan.advance j H x.roots (x.exchange i)) start eq.symm).trans (active_child _ _)
    exact e ▸ h
  let v := fun i => next (u.val.next i) (k i) (t i)
  let out : Certified (j::l) u.val.start G (.fire a k) := by
    refine ⟨.fork u.val fun i => (v i).val, fun i => (v i).property.1, ?_⟩
    change RunClock.branch u.val.active (fun i => (v i).val.policy) =
      RunClock.branch a (fun i => interpret (k i))
    exact congrArg₂ RunClock.branch eq (funext fun i => (v i).property.2)
  exact (congrArg (fun H => Certified (j::l) H G (.fire a k)) start.symm).mp out

def build (jobs : List Job) (F G : Shapes s) (d : Call s (jobs.map Job.batch))
    (valid : ∀ w, Replay G jobs F (interpret d) w) : Certified jobs F G d := by
  match jobs with
  | [] =>
    change Call s [] at d
    cases d
    exact stub F G valid
  | j::l =>
    change Call s (j.batch::l.map Job.batch) at d
    cases d with
    | fire a k => exact extend j l F G a k valid (fun U => build l U G)
termination_by jobs.length

end ThinMatmul.LiveCap.Computed
