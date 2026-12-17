import LiveAttempt
import LiveGuard
namespace ThinMatmul.LiveCap.Inventory
open Population (ell r)
open ThinMatmul.Dyadic (level Pair)
open PackedBranch (Job Shapes Dots Plan Layout Pooled returned inputs outputs events events_spec)
open PackedBranch.Parallel (Flow Relabel Frame Method)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
section
variable {m n d s : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
  {V W D : Dots} {q : Plan s jobs F G} {z : Adaptive} {j : Job}
open PackedBranch.Parallel (capacity cash Split Mark)
open ReaderSwap (Digit rounded width)
open PackedHistory (Rank)
variable {P : Type} {t b c v : ℕ}
variable {k : ℕ} {e : Stamp} {es : List Stamp}
  {a : RunClock.Config} {u : Method (K hm) j}
open ReaderPolicy (TwoMoves choice)
open PackedHistory (History)
open ThinMatmul.Dyadic (Path)

open ClockPlan (Stable)
variable {rs : List Stamp} {ws : List (List Stamp)}

theorem success (hm : 0 < m) (hn : 513 ≤ n) (few : s ≤ 2*n^5)
    (fuel : ℕ) (q : Plan s jobs F G) (x : Board s n ws.length (rs++ws.flatten) V)
    (enough : jobs.length + ws.length < fuel)
    (stable : Stable q) (ordered : List.Forall₂ (Fits a) (rs++ws.flatten) jobs)
    (count : jobs.length ≤ n^20) (small : ∀ j ∈ jobs, j.p+1 ≤ n^2)
    (cash : Fund n s jobs V W) (safe : Safe q x rs ws) :
    (attempt hm hn a W fuel rs ws q x).isSome := by
  have pos : 0 < n := by omega
  induction fuel generalizing jobs F G V rs ws with
  | zero => omega
  | succ fuel ih =>
    cases rs with
    | nil =>
      cases ws with
      | nil =>
        cases ordered
        cases q with
        | done =>
          rw [attempt]
          split
          · rfl
          · exact False.elim (by apply_assumption; exact cash.done pos)
      | cons rs ws =>
        rw [attempt,Option.isSome_map]
        rw [List.length_cons] at enough
        exact ih _ _ (by omega) stable ordered count small cash (safe.refresh hn count)
    | cons e rs =>
      rw [List.cons_append] at ordered
      cases ordered with
      | @cons _ j _ jobs stamp follow =>
        cases q with
        | sort => exact False.elim stable
        | fork l tail =>
          let r := (methodFor hm stamp).property.1
          have small₀ := small j List.mem_cons_self
          have valid : ∀ t ∈ e::rs, t.1.Valid := by
            exact fun t ht => ordered_valid (List.Forall₂.cons stamp follow)
              t (List.mem_append_left _ ht)
          have lo : ∀ i, n^91 ≤ (x j.batch.held).w i := by
            intro i
            exact le_trans (Nat.le_add_right ..) (safe.1 _ i)
          have hi : ∀ i, (x j.batch.held).w i ≤ n^94 := by
            intro i
            exact (safe.2 _ i (blank _)).upper valid
          have later : ∀ h, (attempt hm hn a W fuel rs ws (tail h)
              (advance x l h r)).isSome := by
            intro h
            rw [List.length_cons] at count enough
            exact ih (tail h) _ (by omega) (stable h) follow (by omega)
              (fun y hy => small y (List.mem_cons_of_mem _ hy))
              (cash.step pos (play_pays x l h r hn few small₀ lo))
              (Safe.advance x l tail h r hn small₀ safe)
          rw [attempt,dite_eq_left stamp,dite_eq_left small₀,dite_eq_left hi]
          exact (dite_eq_left later).symm ▸ rfl

end
end ThinMatmul.LiveCap.Inventory
