import ClockRanked
set_option maxHeartbeats 240000
set_option maxRecDepth 4200
namespace ThinMatmul.LiveCap.Computed
open MultiState PackedBranch PackedHistory ClockPlan
open RunClock (State Counts)
open ThinMatmul.Dyadic (Pair)
variable {I J : Type} {s n : ℕ} {F G : Shapes s} {j : Job} {jobs : List Job}

variable {a : RunClock.Config} {c : Counts} {ps : List Pair}
  {x y z X Y Z : ℕ}

def visit (a : RunClock.Config) (p : Pair) (w : State s c) {l : List Batch}
    (tail : State s (a.next p c) → Call s l) :
    Call s (a.visit p c l) :=
  let f := a.rule p false
  let g := a.rule p true
  .fire (w.left f) fun i =>
  .fire (w.right f) fun j =>
  let u := (w.move f i j).turn
  .fire (u.left g) fun r =>
  .fire (u.right g) fun t =>
  tail (u.move g r t).turn

theorem visit_ok (a : RunClock.Config) (p : Pair) (w : State s c) {l : List Batch}
    (tail : State s (a.next p c) → Call s l) :
    interpret (visit a p w tail) = a.play p w (fun u => interpret (tail u)) := by
  rfl

def clock (a : RunClock.Config) : (ps : List Pair) → {c : Counts} →
    State s c → Call s (a.batches ps c)
  | [],_,_ => .stop
  | p::ps,_,w =>
    visit a p (w.side (a.chooseZ p)) fun u => clock a ps (u.side (a.chooseZ p))

theorem clock_ok (a : RunClock.Config) (ps : List Pair) (w : State s c) :
    interpret (clock a ps w) = a.policy ps w := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    let k (u : State s (a.next p (c.side (a.chooseZ p)))) := clock a ps (u.side (a.chooseZ p))
    exact (visit_ok a p (w.side (a.chooseZ p)) k).trans
      (congrArg (a.play p (w.side (a.chooseZ p))) (funext fun u => ih (u.side (a.chooseZ p))))

theorem conform {l r : List Batch} (e : l = r) (k : Call s l) :
    interpret (e ▸ k : Call s r) = (e ▸ interpret k) := by subst r;rfl

def route (v : Route a ps c X Y Z x y z) (F G : Shapes s)
    (w : State s c) (h : At F w X Y Z)
    (g : (List.ofFn G).Perm (ClockPlan.roots (finish a c ps) x y z)) :
    {P : Plan s v.jobs F G // Stable P ∧ P.policy = (v.batches ▸ a.policy ps w)} := by
  let d : Call s (v.jobs.map Job.batch) := v.batches ▸ clock a ps w
  have eq : interpret d = (v.batches ▸ a.policy ps w) := by
    unfold d
    rw [conform,clock_ok]
  let z := build v.jobs F G d (by rw [eq];exact v.replay F G w h g)
  exact ⟨z.val,z.property.1,z.property.2.trans eq⟩

end ThinMatmul.LiveCap.Computed
