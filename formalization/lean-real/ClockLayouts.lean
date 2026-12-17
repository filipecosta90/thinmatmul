import ClockRoad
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

variable {μ : ℕ}

private theorem tag_bound {jobs : List Job} (hn : 257 ≤ n) (T : Trace s n μ)
    (e : jobs.map tag = tags T b) (j : Job) (hj : j ∈ jobs) : j.p+3 ≤ n^2 := by
  have mem := List.mem_map_of_mem (f:=tag) hj
  rw [e] at mem
  obtain ⟨q,hq,m⟩ := List.mem_flatMap.mp mem
  have ne : j.p+1 ≤ 2*q.u := by
    rcases List.mem_append.mp m with h|h <;>
      obtain ⟨b,_,eq⟩ := List.mem_map.mp h <;>
      obtain ⟨_,num⟩ := Prod.mk.inj eq <;> omega
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hq
  have u := (ThinMatmul.Dyadic.band_range (List.mem_reverse.mp hk)).2.1
  have v : ThinMatmul.Dyadic.visits k (level n) ≤ Population.r n :=
    Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have r := (Population.mesh_size hn).2.1
  have sq : 5*n ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right n (by omega)
  omega


structure Bundle (z : Adaptive) (T : Trace s n μ) (ls : List (List ℕ))
    (u v : Edge) (w : State s c) where
  tasks : List (List Job)
  endpoint : Shapes s
  width : Widths n tasks
  same : tasks.flatten.map tag = ls.flatMap (tags T)
  data : Layouts s tasks (eventPools T ls) (pose w u) endpoint
  seen : marked (cfg n z) ls data
  next : {x : State s (finish (cfg n z) c (ls.flatMap (pairs n))) // endpoint = pose x v}

def layouts {ls : List (List ℕ)} {u v : Edge} {c : Counts}
    (h : Road (cfg n z) ls u v) (small : u.h ≤ n)
    (T : Trace s n μ) (w : State s c) (hn : 257 ≤ n)
    (e : Logged (cfg n z) T (ls.flatMap (pairs n)) c) :
    Bundle z T ls u v w := by
  match ls,u,v,h with
  | _,_,_,.done => exact ⟨[],_,by simp [Widths],rfl,.done,trivial,w,rfl⟩
  | _,_,_,@Road.step _ b ls u mid v bridge route =>
    rw [List.flatMap_cons] at e
    have front := e.split.1
    have back := e.split.2
    let pr := bridge.program small w
    have eq : pr.tasks.map tag = tags T b := pr.listed.trans front.labels.symm
    have le : mid.h ≤ n := (by rw [bridge.top] at small; omega)
    let q := layouts route le T (exit (cfg n z) (pairs n b) w) hn back
    have all : (pr.tasks::q.tasks).flatten.map tag = (b::ls).flatMap (tags T) := by
      rw [List.flatten_cons,List.map_append,eq,q.same,List.flatMap_cons]
    refine ⟨pr.tasks::q.tasks,q.endpoint,?_,all,.step pr.q (ZeroTilt.block_same T b pr.tasks eq) q.data,
      ⟨pr.tested,q.seen⟩,?_⟩
    · intro l hl j hj
      rcases List.mem_cons.mp hl with rfl|hl
      · exact ⟨pr.size _ hj,tag_bound hn T eq j hj⟩
      · exact q.width l hl j hj
    · rw [List.flatMap_cons,finish,List.foldl_append];exact q.next

end ThinMatmul.LiveCap.Computed
