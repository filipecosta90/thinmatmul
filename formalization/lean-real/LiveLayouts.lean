import Adaptive
import LiveMarked

/-! Combining the plans without losing any clock certificates. -/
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
variable {μ : ℕ}

variable {s n d : ℕ} {a : RunClock.Config} {c : Counts} {z : Adaptive}
  {w : State s c} {F G : Shapes s}
  {ls us vs : List (List ℕ)} {b : List ℕ}
open PackedBranch (valid enough batches)
variable {jobs : List Job} {u v : Edge}
  {bs before after : List (List Job)} {xs : List Pools} {H B : ℕ} {V : Dots}

def marked (a : RunClock.Config) :
    List (List ℕ) → {bs : List (List Job)} → {xs : List Pools} → {F G : Shapes s} →
    Layouts s bs xs F G → Prop
  | [],_,_,_,_,.done => True
  | b::ls,_,_,_,_,.step q _ tail => Marked a b q ∧ marked a ls tail
  | _,_,_,_,_,_ => False

def Tested (a : RunClock.Config) (ls : List (List ℕ)) (g : Group s H bs V F G) :=
  ∀ {jobs : List Job} {U W : Shapes s} {x : Pools} {D : Dots}
      {before after : List (List Job)} {q : Plan s jobs U W} {ok : Pooled jobs H D x},
    AtBlock q ok g before after → Marked a ((ls[before.length]?).getD []) q

theorem tested (L : Layouts s bs xs F G) (good : marked a ls L)
    (gap : H < 2^B) (ok : valid xs) (fit : enough H B V xs) :
    Tested a ls (L.group gap ok fit) := by
  induction L generalizing ls V with
  | done =>
    intro jobs U W x D before after q ok mem
    cases mem
  | step P count tail ih =>
    cases ls with
    | nil => contradiction
    | cons b ls =>
      change Marked a b P ∧ marked a ls tail at good
      intro jobs U W x D before after q ok mem
      rw [Layouts.group] at mem
      cases mem with
      | head => exact good.1
      | next _ _ _ _ prev => exact ih good.2 _ _ prev

def Widths (n : ℕ) (bs : List (List Job)) :=
  ∀ l ∈ bs, ∀ j ∈ l, ClockPlan.Sized (2*2^n) j ∧ j.p+3 ≤ n^2

def eventPools (T : Trace s n μ) (ls : List (List ℕ)) : List Pools :=
  ls.map fun b i => PackedPool.blockHistory (ZeroTilt.moves T i) (level n) b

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
  have u := (Dyadic.band_range (List.mem_reverse.mp hk)).2.1
  have v : Dyadic.visits k (level n) ≤ Population.r n :=
    Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have r := (Population.mesh_size hn).2.1
  have sq : 5*n ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right n (by omega)
  omega

theorem Land.layouts (h : Land (cfg n z) ls u v) (small : u.h ≤ n)
    (T : Trace s n μ) (w : State s c)
    (hn : 257 ≤ n)
    (e : Logged (cfg n z) T (ls.flatMap (pairs n)) c) :
    ∃ bs G, Widths n bs ∧ bs.flatten.map tag = ls.flatMap (tags T) ∧
      ∃ L : Layouts s bs (eventPools T ls) (pose w u) G,
        marked (cfg n z) ls L ∧ ∃ w : State s (finish (cfg n z) c (ls.flatMap (pairs n))), G = pose w v := by
  induction h generalizing c with
  | done => exact ⟨[],_,by simp [Widths],rfl,.done,trivial,w,rfl⟩
  | @step b ls u mid v bridge route ih =>
    rw [List.flatMap_cons] at e
    obtain ⟨front,back⟩ := e.split
    obtain ⟨jobs,fit,trace,q,good⟩ := bridge.plan small w
    have eq : jobs.map tag = tags T b := trace.trans front.labels.symm
    have le : mid.h ≤ n := (by rw [bridge.top] at small; omega)
    obtain ⟨bs,G,width,same,L,test,out⟩ := ih le (exit (cfg n z) (pairs n b) w) back
    have all : (jobs::bs).flatten.map tag = (b::ls).flatMap (tags T) := by
      rw [List.flatten_cons,List.map_append,eq,same,List.flatMap_cons]
    refine ⟨jobs::bs,G,?_,all,.step q (ZeroTilt.block_same T b jobs eq) L,⟨good,test⟩,?_⟩
    rotate_left
    · rw [List.flatMap_cons,finish,List.foldl_append]; exact out
    intro l hl j hj
    rcases List.mem_cons.mp hl with rfl|hl
    · exact ⟨fit _ hj,tag_bound hn T eq j hj⟩
    · exact width l hl j hj

end
end ThinMatmul.LiveCap
