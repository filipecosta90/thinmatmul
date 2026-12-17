import ClockRecipe

/-! Build a whole chronological list of blocks. Each endpoint is
computed once, starting from the terminal dimensions. -/
set_option maxHeartbeats 600000
set_option maxRecDepth 4200
namespace ThinMatmul.LiveCap.Computed
open MultiState PackedBranch PackedHistory ClockPlan
open RunClock (State Counts)
open ThinMatmul.Dyadic (Pair)
variable {I J : Type} {s n : ℕ} {F G : Shapes s} {j : Job} {jobs : List Job}

open ThinMatmul.Dyadic (level)
open ZeroTilt (pairs tags tag expected)
open SingleRun (mesh Trace)
open Adaptive (cfg)
open Population (ell r)
open PackedFourier (Ticket Chain trace live)
variable {m d k : ℕ} {z : Adaptive} {a : RunClock.Config} {c : Counts}
  {u v t : Edge} {b : List ℕ} {ls us vs : List (List ℕ)}

structure Stage (a : RunClock.Config) (b : List ℕ) (u v : Edge) where
  bottom : b = List.range' v.h b.length
  top : u.h = v.h + b.length
  run : ∀ c, Series a (pairs a.n b) c u.x u.y u.z v.x v.y v.z

inductive Road (a : RunClock.Config) : List (List ℕ) → Edge → Edge → Type
  | done {u : Edge} : Road a [] u u
  | step {b : List ℕ} {bs : List (List ℕ)} {u v t : Edge} : Stage a b u v → Road a bs v t → Road a (b::bs) u t

def Road.split (us vs : List (List ℕ)) {u : Edge} (q : Road a (us ++ vs) u t) :
    Σ v, Road a us u v × Road a vs v t := by
  match us with
  | [] => exact ⟨_,.done,q⟩
  | i::l =>
    change Road a (i::(l++vs)) u t at q
    cases q with
    | step h tail =>
      let r := Road.split l vs tail
      exact ⟨r.1,.step h r.2.1,r.2.2⟩

theorem Road.valid (g : Road a ls u t) : Land a ls u t := by
  induction g with
  | done => exact .done
  | step h _ ih => exact .step ⟨h.bottom,h.top,fun c => ⟨_,(h.run c).property⟩⟩ ih

def climb (a : RunClock.Config) (ls : List (List ℕ)) (v : Edge) (k : ℕ)
    (flat : ls.reverse.flatten = List.range' v.h k) :
    Σ u, {_p : Road a ls u v // u.h = v.h+k} := by
  match ls with
  | [] =>
    have := congrArg List.length flat
    simp at this
    exact ⟨v,.done,by omega⟩
  | b::ls =>
    rw [List.reverse_cons,List.flatten_append,List.flatten_singleton] at flat
    let j := ls.reverse.flatten.length
    have sum : k = j+b.length := by
      have := congrArg List.length flat
      simp only [List.length_append,List.length_range'] at this
      exact this.symm
    rw [sum,← List.range'_append,one_mul] at flat
    have both := List.append_inj flat (show j = (List.range' v.h j).length by simp)
    let t := climb a ls v j both.1
    let edge := t.1
    have level' : edge.h = v.h+j := t.2.property
    have bottom : b = List.range' edge.h b.length := by rw [level']; exact both.2
    have path : ThinMatmul.Dyadic.Path (pairs a.n b).reverse (2^edge.h) (2^(edge.h+b.length)) := by
      have p := ReaderPolicy.DyadicBlock.itin_path (level a.n) edge.h b.length
      rw [← show pairs a.n b = ReaderPolicy.DyadicBlock.itinerary (level a.n) edge.h b.length by
        conv_lhs => rw [bottom]
        rfl] at p
      exact p
    let h := recipe a (pairs a.n b) path edge.x edge.y edge.z edge.left edge.right
    let g : Edge := ⟨edge.h+b.length,h.X,h.Y,h.Z,h.left,h.right⟩
    exact ⟨g,.step ⟨bottom,rfl,h.run⟩ t.2.val,by change edge.h+b.length = _;omega⟩

def plan (hn : 257 ≤ n) (z : Adaptive) :
    Σ u, {_p : Road (cfg n z) (region n) u last // u.h = n} := by
  have h := region_order hn
  rw [List.range_eq_range'] at h
  let t := climb (cfg n z) (region n) last n h
  exact ⟨t.1,t.2.val,t.2.property.trans (Nat.zero_add _)⟩

structure Program (a : RunClock.Config) (b : List ℕ) (u v : Edge) (w : State s c) where
  tasks : List Job
  q : Plan s tasks (pose w u) (pose (exit a (pairs a.n b) w) v)
  size : ∀ j ∈ tasks, Sized (2*2^a.n) j
  listed : tasks.map tag = ClockPlan.script a (pairs a.n b) c
  tested : Marked a b q

def Stage.program (p : Stage a b u v) (small : u.h ≤ a.n) (w : State s c) :
    Program a b u v w := by
  let h := p.run c
  have fit : u.x+u.y+u.z+2 ≤ 2*2^a.n := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) small
    have := u.left
    have := u.right
    omega
  let k := route h.val _ _ w (pose_at w u) (pose_at (exit a (pairs a.n b) w) v).permutation
  refine ⟨h.val.jobs,k.val,fun j hj => (h.val.sizes j hj).mono fit,h.val.listed,k.property.1,h.property,
    v.h,p.bottom,by rw [←p.top];exact small,?_,pose_x _ _,c,w,h.val.batches,k.property.2⟩
  intro i
  rw [←p.top]
  exact pose_x _ _ _

end ThinMatmul.LiveCap.Computed
