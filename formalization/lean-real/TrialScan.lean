import SeedWidths

/-! Keep the answer of each arithmetic test, not just the number
of tests. The loop evaluates every index including rejected ones.
The index zero of a greatest-index search is its default. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace ThinMatmul.BudgetTransfer.Flat.Sweep.Trial
open Cascade.Compile SmoothOrders
variable {R r s t n l w k z : ℕ} {α β : Type}

structure Run (x : α) (t : ℕ) where
  out : α × ℕ
  ok : out.1 = x
  paid : out.2 ≤ t

namespace Run
variable {x y : α}

def cast (a : Run x t) (e : x = y) : Run y t := ⟨a.out,a.ok.trans e,a.paid⟩

def widen (a : Run x t) (h : t ≤ s) : Run x s := ⟨a.out,a.ok,a.paid.trans h⟩

def charge (a : Run x t) (m : ℕ) : Run x (t+m) :=
  ⟨(a.out.1,a.out.2+m),a.ok,Nat.add_le_add_right a.paid _⟩

def both {x y : Bool} (a : Run x t) (b : Run y s) : Run (x && y) (t+s+1) :=
  ⟨(a.out.1 && b.out.1,a.out.2+b.out.2+1),by simp only [a.ok,b.ok],
    Nat.succ_le_succ (Nat.add_le_add a.paid b.paid)⟩

def all (L : List α) (f : α → Bool) (a : ∀ i ∈ L, Run (f i) t) :
    Run (L.all f) (L.length*(t+2)) := by
  match L with
  | [] => exact ⟨(true,0),rfl,Nat.zero_le _⟩
  | i::L =>
    rw [List.all_cons,List.length_cons,Nat.succ_mul]
    let b := (a i List.mem_cons_self).both (all L f (fun j h => a _ (List.mem_cons_of_mem i h)))
    exact (b.charge 1).widen (by omega)

def keep (L : List α) (f : α → Bool) (a : ∀ i ∈ L, Run (f i) t) :
    Run (L.filter f) (L.length*(t+4)) := by
  match L with
  | [] => exact ⟨([],0),rfl,Nat.zero_le _⟩
  | i::L =>
    let b := a i List.mem_cons_self
    let c := keep L f (fun j h => a _ (List.mem_cons_of_mem i h))
    exact ⟨(if b.out.1 then i::c.out.1 else c.out.1,b.out.2+c.out.2+4),
      by simp only [b.ok,c.ok,List.filter_cons], by
        dsimp only
        rw [List.length_cons,Nat.succ_mul]
        have := b.paid; have := c.paid;omega⟩

def greatest (n : ℕ) (f : ℕ → Bool) (a : ∀ i ≤ n, Run (f i) t) :
    Run (Nat.findGreatest (fun i => f i = true) n) (n*(t+4)) := by
  match n with
  | 0 => exact ⟨(0,0),rfl,Nat.zero_le _⟩
  | n+1 =>
    let b := a (n+1) le_rfl
    let c := greatest n f (fun i hi => a i (Nat.le_succ_of_le hi))
    exact ⟨(if b.out.1 then n+1 else c.out.1,b.out.2+c.out.2+4),
      by simp only [b.ok,c.ok,Nat.findGreatest_succ],by
        dsimp only
        rw [Nat.succ_mul]
        have := b.paid;have := c.paid;omega⟩

def next {u : ℕ} {f : ℕ → β} (b : Run u s) (h : u ≤ R)
    (a : ∀ i ≤ R, Run (f i) t) : Run (f u) (s+t) :=
  let r := a b.out.1 (b.ok.symm ▸ h)
  ⟨(r.out.1,b.out.2+r.out.2),r.ok.trans (congrArg f b.ok),Nat.add_le_add b.paid r.paid⟩

end Run

theorem best (f : ℕ → Bool) (b : k ≤ n)
    (hf : 0 < k → f k = true) (ub : ∀ i ≤ n, f i = true → i ≤ k) :
    Nat.findGreatest (fun i => f i = true) n = k := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [Nat.findGreatest_succ]
    split
    · rename_i h
      exact Nat.le_antisymm (ub _ le_rfl h) b
    · rename_i h
      have l : k ≤ n := by
        by_contra bad
        have : n+1=k := by omega
        exact h (this.symm ▸ hf (by omega))
      exact ih l (fun i hi => ub i (Nat.le_succ_of_le hi))

end ThinMatmul.BudgetTransfer.Flat.Sweep.Trial
