import MeshPlan

/-! Turn a play into actual single-job groups. The intermediate
shape arrays are computed from the current inputs; the lists in the
play certificate are needed only for proofs. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
namespace ThinMatmul.Aspect.Splits.Mesh
open PackedBranch
open ClockPlan
open MultiState (Shape)
open LiveCap.Computed
variable {s n m t H : ℕ} {j : Job} {F G : Shapes s}
  {jobs : List Job} {A B : List Shape} {V : Dots}

def NoSort : {bs : List (List Job)} → {V : Dots} → {F G : Shapes s} →
    Group s H bs V F G → Prop
  | _,_,_,_,.done => True
  | _,_,_,_,.step p _ _ tail => ClockPlan.Stable p ∧ NoSort tail

def Legal (jobs : List Job) (F : Shapes s) :=
  ∃ B, Play jobs (List.ofFn F) B

def Completed (jobs : List Job) (F G : Shapes s) :=
  ∀ B, Play jobs (List.ofFn F) B → (List.ofFn G).Perm B

def Block (n : ℕ) (jobs : List Job) (F : Shapes s) (V : Dots) :=
  Σ G : Shapes s, {q : Group s (n^50) (singles jobs) V F G //
    NoSort q ∧ Completed jobs F G}

theorem succeed (a : Layout s j) (eq : F = a.start) (h : Legal (j::jobs) F) :
    Legal jobs (base a) := by
  obtain ⟨B,p⟩ := h
  exact ⟨B,by rw [base_def];exact play_tail p a eq _⟩

attribute [local csimp] Storage.returned_compiled

def prepend (a : Layout s j) (eq : F = a.start)
    (fit : Ready n (j::jobs) V)
    (rest : Block n jobs (base a) (returned [j] (n^50) V)) :
    Block n (j::jobs) F V := by
  subst F
  let plan := single a (base a) rfl
  refine ⟨rest.1,.step plan.val (pools a) (correct a fit.1) rest.2.val,⟨plan.property,
      rest.2.property.1⟩,?_⟩
  intro B play
  apply rest.2.property.2
  rw [base_def]
  exact play_tail play a rfl _

def cut (n : ℕ) (jobs : List Job) (F : Shapes s) (V : Dots)
    (h : Legal jobs F) (fit : Ready n jobs V) : Block n jobs F V := by
  match jobs with
  | [] =>
    refine ⟨F,.done,trivial,?_⟩
    intro B p
    cases p with | nil e => exact e
  | j::jobs =>
    let pick := choose F j (by obtain ⟨_,p⟩ := h; exact play_front p)
    let rest := cut n jobs (base pick.val) (returned [j] (n^50) V)
      (succeed pick.val pick.property h) fit.2
    exact prepend pick.val pick.property fit rest
termination_by jobs.length

theorem advance {u v : List Job} (p : Completed u F G)
    (h : Play (u++v) (List.ofFn F) B) : Play v (List.ofFn G) B := by
  obtain ⟨C,l,r⟩ := h.cut
  exact r.reorder (p C l) (.refl _)

end ThinMatmul.Aspect.Splits.Mesh
