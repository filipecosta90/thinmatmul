import Adaptive
import LiveClock

/-! Every plan has the actual numbered clock policy. Only its last
node may reorder the roots. -/
namespace ThinMatmul.LiveCap
open Population (ell r)
open ThinMatmul.Dyadic (level Pair)
open SingleRun (Trace mesh)
open PackedBranch (Job Shapes Dots Layouts Pools finalDots loan pools Plan Group Pooled)
open PackedFourier (Ticket)
open BlockVariance (parts)
open RunClock (Counts State)
open ClockPlan (Route At finish Stable)
open ZeroTilt (pairs tags tag expected)
open Adaptive (cfg)
noncomputable section

variable {s n d : ℕ} {a : RunClock.Config} {c : Counts} {z : Adaptive}
  {w : State s c} {F G : Shapes s}
  {ls us vs : List (List ℕ)} {b : List ℕ}
open MultiState (rootX rootY rootZ)
variable {jobs : List Job} {u v : Edge}

def pose (w : State s c) (u : Edge) : Shapes s := fun i =>
  if i ∈ w.x then rootX u.y u.z else
    if i ∈ w.y then rootY u.x u.z else rootZ u.x u.y

theorem pose_at (w : State s c) (u : Edge) : At (pose w u) w u.x u.y u.z := by
  have h := w.disjoint.2.2.2
  refine ⟨fun i m => by simp [pose,m],?_,?_⟩
  · intro i m
    have ne : i ∉ w.x := fun t => (h i).2.1 t |>.1 m
    simp [pose,m,ne]
  · intro i m
    have nx : i ∉ w.x := fun t => ((h i).2.1 t).2 m
    have ny : i ∉ w.y := fun t => (h i).2.2 t m
    simp [pose,nx,ny]

theorem pose_x (w : State s c) (u : Edge) (i : Fin s) : (pose w u i).x = 2^u.h := by
  unfold pose
  split
  · exact u.right
  · split <;> exact u.left

theorem pose_live (w : State s c) (u : Edge) : PackedFourier.live (pose w u) := by
  intro i
  simp only [pose]
  split
  · simp [rootX]
  · split <;> simp [rootY,rootZ]

def advance (a : RunClock.Config) (p : Pair) (w : State s c) : State s (a.advance p c) :=
  let f := a.rule p false
  let g := a.rule p true
  let w₀ := w.side (a.chooseZ p)
  let next := fun {d : Counts} (t : State s d) (h : RunClock.Rule) =>
    (t.move h ⟨0,PackedHistory.bin_pos (h.Y d).fit⟩ ⟨0,PackedHistory.bin_pos (h.Z d).fit⟩).turn
  (next (next w₀ f) g).side (a.chooseZ p)

def exit (a : RunClock.Config) : (ps : List Pair) → {c : Counts} → State s c → State s (finish a c ps)
  | [],_,w => w
  | p::ps,_,w => exit a ps (advance a p w)

/-- Witnesses include the exact input and output axes, even for
roots inactive in an individual job. -/
structure Marked (a : RunClock.Config) (b : List ℕ) (q : Plan s jobs F G) : Prop where
  stable : Stable q
  ordered : Exact a (pairs a.n b) jobs
  policy : ∃ b₀, b = List.range' b₀ b.length ∧ b₀+b.length ≤ a.n ∧
    (∀ i, (F i).x = 2^(b₀+b.length)) ∧ (∀ i, (G i).x = 2^b₀) ∧
    ∃ (c : Counts) (w : State s c)
      (e : a.batches (pairs a.n b) c = jobs.map Job.batch),
      q.policy = (e ▸ a.policy (pairs a.n b) w)

theorem Bridge.plan (p : Bridge a b u v) (small : u.h ≤ a.n) (w : State s c) :
    ∃ jobs, (∀ j ∈ jobs, ClockPlan.Sized (2*2^a.n) j) ∧
      jobs.map tag = ClockPlan.script a (pairs a.n b) c ∧
      ∃ q : Plan s jobs (pose w u) (pose (exit a (pairs a.n b) w) v), Marked a b q := by
  obtain ⟨route,ordered⟩ := p.choose c
  have fit : u.x+u.y+u.z+2 ≤ 2*2^a.n := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) small
    have := u.left
    have := u.right
    omega
  obtain ⟨q,stable,e⟩ := route.plan (pose_at w u) (pose_at (exit a (pairs a.n b) w) v).permutation
  refine ⟨route.jobs,fun j hj => (route.sizes j hj).mono fit,route.listed,q,stable,ordered,
    v.h,p.bottom,by rw [← p.top]; exact small,?_,pose_x _ _,c,w,route.batches,e⟩
  intro i
  rw [← p.top]
  exact pose_x _ _ _

end
end ThinMatmul.LiveCap
