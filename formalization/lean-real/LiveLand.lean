import Adaptive
import LiveJobs

/-! List the endpoint shapes before the policies are chosen. A block
starts one factor of two higher for each of its bands. -/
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

structure Edge where
  h : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  left : x + 1 = 2^h
  right : y + z + 1 = 2^h

def last : Edge := ⟨0,0,0,0,rfl,rfl⟩

structure Bridge (a : RunClock.Config) (b : List ℕ) (u v : Edge) : Prop where
  bottom : b = List.range' v.h b.length
  top : u.h = v.h + b.length
  choose : ∀ c, ∃ R : Route a (pairs a.n b) c u.x u.y u.z v.x v.y v.z, Exact a (pairs a.n b) R.jobs

inductive Land (a : RunClock.Config) : List (List ℕ) → Edge → Edge → Prop
  | done {u} : Land a [] u u
  | step {b bs u v t} : Bridge a b u v → Land a bs v t → Land a (b::bs) u t

namespace Land
variable {u v t : Edge}

theorem split (h : Land a (us ++ vs) u t) :
    ∃ v, Land a us u v ∧ Land a vs v t := by
  induction us generalizing u with
  | nil => exact ⟨_,.done,h⟩
  | cons j js ih =>
    cases h with
    | step step tail =>
      obtain ⟨v,h₁,h₂⟩ := ih tail
      exact ⟨v,.step step h₁,h₂⟩

theorem smaller (h : Land a ls u v) : v.h ≤ u.h := by
  induction h with
  | done => exact le_rfl
  | step step _ ih => rw [step.top]; omega

theorem build (a : RunClock.Config) (ls : List (List ℕ)) (v : Edge) (k : ℕ)
    (flat : ls.reverse.flatten = List.range' v.h k) :
    ∃ u, u.h = v.h+k ∧ Land a ls u v := by
  induction ls generalizing k with
  | nil =>
    have := congrArg List.length flat
    simp at this
    exact ⟨v,by omega,.done⟩
  | cons b ls ih =>
    rw [List.reverse_cons,List.flatten_append,List.flatten_singleton] at flat
    let j := ls.reverse.flatten.length
    have sum : k = j+b.length := by
      have := congrArg List.length flat
      simp only [List.length_append,List.length_range'] at this
      exact this.symm
    rw [sum,← List.range'_append,one_mul] at flat
    have split := List.append_inj flat (show j = (List.range' v.h j).length by simp)
    obtain ⟨t,level',land⟩ := ih j split.1
    have bottom : b = List.range' t.h b.length := by rw [level']; exact split.2
    have path : Dyadic.Path (pairs a.n b).reverse (2^t.h) (2^(t.h+b.length)) := by
      have p := ReaderPolicy.DyadicBlock.itin_path (level a.n) t.h b.length
      rw [← show pairs a.n b = ReaderPolicy.DyadicBlock.itinerary (level a.n) t.h b.length by
        conv_lhs => rw [bottom]
        rfl] at p
      exact p
    obtain ⟨X,Y,Z,hx,hy,run⟩ := recipe a path t.x t.y t.z t.left t.right
    exact ⟨⟨_,X,Y,Z,hx,hy⟩,by change t.h+b.length = _; omega,
      .step ⟨bottom,rfl,run⟩ land⟩

end Land

def region (n : ℕ) := (mesh n).reverse.flatMap (blocks n)

theorem region_order (hn : 257 ≤ n) : (region n).reverse.flatten = List.range n := by
  have eq : ∀ ls : List (List ℕ), ((ls.reverse.flatMap (blocks n)).reverse).flatten = ls.flatten := by
    intro ls
    induction ls with
    | nil => simp
    | cons b ls ih =>
      rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.reverse_append,
        List.flatten_append,ih,blocks,List.reverse_reverse,BlockVariance.parts_flat
          (Nat.pow_pos (Population.ell_pos n)),List.flatten_cons]
  rw [region,eq,mesh,BlockVariance.groups_flat
    (Nat.mul_pos (Population.mesh_size hn).1 (Population.ell_pos n))]

theorem land (hn : 257 ≤ n) (z : Adaptive) :
    ∃ u, u.h = n ∧ Land (cfg n z) (region n) u last := by
  have h := region_order hn
  rw [List.range_eq_range'] at h
  obtain ⟨u,x,w⟩ := Land.build (cfg n z) (region n) last n h
  exact ⟨u,by rw [x]; exact Nat.zero_add _,w⟩

end
end ThinMatmul.LiveCap
