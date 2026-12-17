import Adaptive
import LiveGuard
import LiveMapped

/-! Full realization with payments at every branch and the prescribed
address layout on the cropped input. -/
namespace ThinMatmul.LiveCap.Inventory
open Population (ell r)
open ThinMatmul.Dyadic (level Pair)
open PackedBranch (Job Shapes Dots Plan Layout Pooled returned inputs outputs events events_spec)
open PackedBranch.Parallel (Flow Relabel Frame Method)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
noncomputable section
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

theorem finish_map (hm : 0 < m) (hn : 0 < n) (x : Board s n 0 [] V)
    (ordered : List.Forall₂ (Fits a) [] jobs) (cash : Fund n s jobs V W) :
    ∃ f : Flow (K hm) s W q V, Routed.Ready n f ∧ Mapped a [] [] x f := by
  cases ordered
  cases q with
  | done =>
    let ret := Relabel.inclusion (cash.done hn)
    exact ⟨.done ret,trivial,.done x ret⟩

theorem build_map (hm : 0 < m) (hn : 513 ≤ n) (few : s ≤ 2*n^5)
    (fuel : ℕ) (q : Plan s jobs F G) (x : Board s n k es V)
    (enough : jobs.length + ws.length ≤ fuel)
    (stable : Stable q) (ordered : List.Forall₂ (Fits a) es jobs)
    (flat : es = rs ++ ws.flatten) (reserve : k = ws.length)
    (count : jobs.length ≤ n^20) (small : ∀ j ∈ jobs, j.p+1 ≤ n^2)
    (cash : Fund n s jobs V W) (safe : Safe q x rs ws) :
    ∃ f : Flow (K hm) s W q V, Routed.Ready n f ∧ Mapped a rs ws x f := by
  have pos : 0 < n := by omega
  induction fuel generalizing jobs F G V k es rs ws with
  | zero =>
    have hw : ws = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ws
    have he : es = [] := List.eq_nil_of_length_eq_zero (by have := ordered.length_eq;omega)
    rw [he] at flat
    subst es
    simp only [List.flatten_nil,List.append_nil] at flat
    subst rs
    subst k
    exact finish_map hm pos x ordered cash
  | succ fuel ih =>
    cases rs with
    | nil =>
      cases ws with
      | nil =>
        simp only [List.flatten_nil,List.nil_append] at flat
        subst es;subst k
        exact finish_map hm pos x ordered cash
      | cons rs ws =>
        rw [List.length_cons] at reserve enough
        subst k
        rw [List.nil_append,List.flatten_cons] at flat
        obtain ⟨f,ready,cert⟩ :=
          ih q (fun i => renew (x i)) (ws:=ws) (rs:=rs) (by omega)
            stable ordered flat rfl count small cash (safe.refresh hn count)
        exact ⟨f,ready,.renew x cert⟩
    | cons e rs =>
      rw [List.cons_append] at flat
      subst es
      cases ordered with
      | @cons _ j _ jobs stamp follow =>
        cases q with
        | sort => exact False.elim stable
        | fork l tail =>
          obtain ⟨u,r,method⟩ := exact_method hm stamp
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
          have later : ∀ h, ∃ g : Flow (K hm) s W (tail h) ((play x l r).leave l h),
              Routed.Ready n g ∧ Mapped a rs ws (advance x l h r) g := by
            intro h
            rw [List.length_cons] at count enough
            exact ih (tail h) _ (by omega) (stable h) follow rfl reserve (by omega)
              (fun y hy => small y (List.mem_cons_of_mem _ hy))
              (cash.step pos (play_pays x l h r hn few small₀ lo))
              (Safe.advance x l tail h r hn small₀ safe)
          choose g ready cert using later
          exact ⟨.fork (play x l r) g,⟨play_ready x l r hn small₀ hi,ready⟩,
            .fork x l tail r method cert⟩

theorem mapped (hm : 0 < m) (z : Adaptive) (q : Plan s jobs F G) (u : Site n d s jobs V)
    (h : Marked (cfg n z) u.chunk q)
    (hk : windows n u.chunk = k+1) (cuts : sheets n u.chunk = rs::ws) :
    ∃ f : Flow (K hm) s (returned jobs (n^50) V) q u.kept, Routed.Ready n f ∧
      Mapped (cfg n z) rs ws (start u hk) f := by
  have count : jobs.length ≤ n^20 := le_trans (Nat.le_succ _) (u.few_plus h)
  have flat := sheets_flat n u.chunk
  have size := sheets_length n u.chunk
  rw [cuts,List.flatten_cons] at flat
  rw [cuts,List.length_cons,hk] at size
  have hn := u.hn
  refine build_map hm hn (u.narrow.trans (Nat.mul_le_mul_left 2 u.hd)) _ q
    (start u hk) le_rfl h.stable h.ordered flat.symm (by omega) count
    (h.size (by change 257 ≤ n;omega)) (u.kept_fund h) ?_
  refine ⟨fun _ _ => floor_start hn count,?_⟩
  intro i p v
  have f := sheets_start hn h v p i
  rw [cuts] at f
  exact f

end
end ThinMatmul.LiveCap.Inventory
