import Adaptive
import LiveCharge

/-! Enough headroom remains for every continuation of a rank prefix. -/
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

variable {rs : List Stamp} {ws : List (List Stamp)}
    {i : Fin 3} {c₀ : Bits} {U : ℕ}

theorem fee_floor (i : Fin 3) (c : Bits) (valid : ∀ e ∈ rs, e.1.Valid) :
    0 < price false i c rs ∧ price false i c rs ≤ price true i c rs := by
  induction rs generalizing c with
  | nil => exact ⟨Nat.zero_lt_one,le_rfl⟩
  | cons e rs ih =>
    obtain ⟨p,h⟩ := fee_valid i (c 0) (valid e List.mem_cons_self)
    obtain ⟨t,r⟩ := ih (skip c 1) (fun e he => valid e (List.mem_cons_of_mem _ he))
    exact ⟨Nat.mul_pos p t,Nat.mul_le_mul h r⟩

theorem Forecast.upper (h : Forecast n i c₀ v (rs::ws)) (valid : ∀ e ∈ rs, e.1.Valid) :
    v ≤ n^94 := by
  rw [Forecast] at h
  obtain ⟨p,le⟩ := fee_floor i c₀ valid
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ le).trans h.1) p

theorem Forecast.step (h : Forecast n i c₀ v ((e::rs)::ws)) (valid : e.1.Valid)
    (cost : U * fee false i e (c₀ 0) ≤ v * fee true i e (c₀ 0)) :
    Forecast n i (skip c₀ 1) U (rs::ws) := by
  rw [Forecast,price,price,← Nat.mul_assoc] at h
  rw [Forecast]
  refine ⟨?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (fee_valid i (c₀ 0) valid).1
    rw [Nat.mul_right_comm,Nat.mul_right_comm (n^94),Nat.mul_assoc (n^94)]
    exact (Nat.mul_le_mul_right _ cost).trans h.1
  · rw [skip_add,Nat.add_comm 1]
    exact h.2

theorem floor_start (hn : 513 ≤ n) (few : jobs.length ≤ n^20) :
    n^91 + jobs.length*n^10 ≤ n^92 := by
  have cap := (Nat.mul_le_mul_right (n^10) few).trans_eq (pow_add n 20 10).symm
  have t := cap.trans (Nat.pow_le_pow_right (by omega) (by decide : 20+10 ≤ 91))
  rw [show 92 = 91+1 by rfl,pow_succ n 91]
  exact (Nat.add_le_add_left t _).trans (by rw [← Nat.mul_two];exact Nat.mul_le_mul_left _ (by omega))

def Safe (q : Plan s jobs F G) (x : Board s n k es V) (rs : List Stamp)
    (ws : List (List Stamp)) : Prop :=
  (∀ i p, n^91 + jobs.length*n^10 ≤ (x i).w p) ∧
    ∀ i p v, Forecast n i (signal q v p) ((x i).w p) (rs::ws)

theorem Safe.refresh {x : Board s n (k+1) es V} (h : Safe q x [] (rs::ws))
    (hn : 513 ≤ n) (few : jobs.length ≤ n^20) :
    Safe q (fun i => renew (x i)) rs ws := by
  refine ⟨fun _ _ => floor_start hn few,?_⟩
  intro i p v
  have y := h.2 i p v
  rw [Forecast] at y
  have eq : skip (signal q v p) ([] : List Stamp).length = signal q v p := by
    funext t; simp [skip]
  rw [eq] at y
  exact y.2

variable (x : Board s n k (e::es) V) (l : Layout s j)
    (tail : ∀ h, Plan s jobs (l.next h) G) (h : Rank j.batch)
    (v' : History (jobs.map Job.batch)) (r : Match a e u)
theorem Safe.advance (hn : 513 ≤ n) (small : j.p+1 ≤ n^2)
    (ok : Safe (.fork l tail) x (e::rs) ws) :
    Safe (tail h) (advance x l h r) rs ws := by
  constructor
  · intro i p
    have low := ok.1 i p
    have fee := advance_floor x l h r hn small i p
    rw [List.length_cons,Nat.succ_mul] at low
    omega
  · intro i p v
    have m := (ok.2 i p (h,v)).step r.stamp.valid (advance_charge x l tail h v r i p)
    rw [signal_tail] at m
    exact m

def blank : (bs : List PackedHistory.Batch) → History bs
  | [] => ()
  | b::bs => (⟨0,PackedHistory.bin_pos b.fit⟩, blank bs)

theorem ordered_valid (h : List.Forall₂ (Fits a) es jobs) :
    ∀ e ∈ es, e.1.Valid := by
  induction h with
  | nil => simp
  | cons f _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl|t
    · exact f.valid
    exact ih e t

end
end ThinMatmul.LiveCap.Inventory
