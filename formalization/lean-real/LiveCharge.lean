import Adaptive
import LiveForecast

/-! At every cut, each width is charged only when the actual
reader can grow it. -/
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

variable (x : Board s n k (e::es) V) (l : Layout s j)
    (tail : ∀ h, Plan s jobs (l.next h) G) (h : Rank j.batch)
    (v' : History (jobs.map Job.batch)) (r : Match a e u)

theorem signal_first (p : Fin s) :
    signal (.fork l tail) (h,v') p 0 = RunClock.bit l.active h p :=
  RunClock.first l.active (fun i => (tail i).policy) h v' p

theorem signal_tail (p : Fin s) :
    skip (signal (.fork l tail) (h,v') p) 1 = signal (tail h) v' p := by
  funext i
  rw [skip,Nat.add_comm]
  exact RunClock.later l.active (fun i => (tail i).policy) h v' p i

include r in
theorem active_charge (p : Fin j.batch.s)
    (g : ReaderSwap.grows u.second (Split.bits l.active h p)) :
    paysAt j.batch.held e (signal (.fork l tail) (h,v') (l.position p) 0) := by
  rw [paysAt,signal_first]
  by_cases zero : j.batch.held = 0
  · rw [ite_eq_left zero]
    have he := r.stamp.held.symm.trans zero
    cases h₂ : e.2.2 <;> cases h₁ : e.2.1 <;> cases hz : a.chooseZ e.1 <;> simp [h₂,h₁,hz] at he ⊢
  rw [ite_eq_right zero,RunClock.bit]
  have mem : l.position p ∈ l.active.roots :=
    List.mem_map.mpr ⟨p,List.mem_finRange _,rfl⟩
  have ne : ¬ 0 = j.batch.held := Ne.symm zero
  simp only [ite_eq_left (show 0 ≠ j.batch.held ∧ l.position p ∈ l.active.roots from ⟨ne,mem⟩)]
  rw [r.second,ReaderSwap.grows,Split.bits,PackedHistory.Active.labels,l.root_eq] at g
  split
  · simp
  · rename_i he
    simp [he] at g
    simp [g]

theorem fee_valid (i : Fin 3) (b : Option Bool) (valid : e.1.Valid) :
    0 < fee false i e b ∧ fee false i e b ≤ fee true i e b := by
  have := valid.1
  unfold fee
  split <;> simp; omega

theorem advance_charge (i : Fin 3) (p : Fin s) :
    let b := signal (.fork l tail) (h,v') p 0
    (advance x l h r i).w p * fee false i e b ≤ (x i).w p * fee true i e b := by
  dsimp only
  have weak := (fee_valid i (signal (.fork l tail) (h,v') p 0) r.stamp.valid).2
  by_cases hi : i = j.batch.held
  · subst i
    have eq := l.split.at_read p
    cases pos : l.split.read p with
    | inl a =>
      rw [pos] at eq
      change l.position a = p at eq
      subst p
      rw [active_width]
      by_cases g : ReaderSwap.grows u.second (Split.bits l.active h a)
      · have pay := active_charge l tail h v' r a g
        simp only [fee,ite_eq_left pay,Bool.false_eq_true,↓reduceIte]
        have step := ReaderSwap.update_le u.pos u.second (Split.bits l.active h a) true
          ((x j.batch.held).w (l.position a))
        have eq : e.1.u = u.n + 1 := by have := r.parameter; have := r.stamp.valid.1;omega
        rw [← r.parameter,eq]
        exact step
      exact Nat.mul_le_mul (ReaderSwap.update_skip u.pos u.second (Split.bits l.active h a)
        true _ (by simpa using g)) weak
    | inr a =>
      rw [pos] at eq
      subst p
      rw [passive_width]
      exact Nat.mul_le_mul_left _ weak
  rw [other_width _ _ _ _ i hi]
  exact Nat.mul_le_mul_left _ weak

theorem advance_floor (hn : 513 ≤ n) (small : j.p+1 ≤ n^2) (i : Fin 3) (p : Fin s) :
    (x i).w p ≤ (advance x l h r i).w p + n^10 := by
  by_cases hi : i = j.batch.held
  · subst i
    have eq := l.split.at_read p
    cases pos : l.split.read p with
    | inl a =>
      rw [pos] at eq
      change l.position a = p at eq
      subst p
      rw [active_width]
      have chunk : ReaderSwap.chunk u.second u.n ≤ n^10 := by
        refine (ReaderSwap.chunk_bound _ _).trans ?_
        refine (Nat.mul_le_mul (show 2 ≤ n by omega)
          (Nat.pow_le_pow_left (width_bound u small) 3)).trans ?_
        rw [← pow_mul,← pow_succ']
        exact Nat.pow_le_pow_right (by omega) (by decide)
      have low := ReaderSwap.update_lower u.pos u.second (Split.bits l.active h a) true
        ((x j.batch.held).w (l.position a))
      have loss := ReaderSwap.round_loss u.pos u.second ((x j.batch.held).w (l.position a))
      simp only [ReaderSwap.update,ReaderSwap.loss,↓reduceIte] at low
      omega
    | inr a =>
      rw [pos] at eq
      subst p
      rw [passive_width]
      omega
  rw [other_width _ _ _ _ i hi]
  omega

end
end ThinMatmul.LiveCap.Inventory
