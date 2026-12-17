import MeshScanTape

/-! Replay the four output dimensions by division and multiplication
on the actual per-group numerators and denominators. Displaying the
operand bound also accounts for the two nonuniform side loans. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5400
namespace ThinMatmul.Aspect.Mesh
open Scale Straight WordRAM ShortListScale
open Population (ell r)
variable {n d M a b c : ℕ} {ad : Filtered 150001}

namespace Counters
open PackedBranch (batches Dots)
open Loan (trace roll pay)
open SingleRun (run issued ranks price)
variable {ts : List Loan} {I R i j k : ℕ} {V : Dots} {s : Size} {B : ℕ}
attribute [local csimp] Engine.seed_eq Engine.capital_eq Engine.index_eq Engine.refund_eq
  Engine.withdraw_eq Engine.balance_eq Engine.amount_eq Engine.stretch_eq

def quotient (x p b : ℕ) : ℕ × ℕ :=
  (x/p*b, 8*(x+p+b+1)^2)

theorem quotient_operands (h : i ≤ R) (ok : 0 < i/j*k ∧ i/j*k ≤ R) :
    0<j ∧ j ≤ R ∧ 0<k ∧ k ≤ R ∧ i/j ≤ R := by
  have pos : 0 < i/j := Nat.pos_of_ne_zero (fun q => by simpa [q] using ok.1)
  have h₁ : 0 < j := Nat.pos_of_ne_zero (fun q => by simp [q] at pos)
  have h₂ : 0 < k := Nat.pos_of_ne_zero (fun q => by simpa [q] using ok.1)
  have h₃ : j ≤ i := le_of_not_gt (fun e => pos.ne' (Nat.div_eq_of_lt e))
  exact ⟨h₁,h₃.trans h,h₂,(Nat.le_mul_of_pos_left k pos).trans ok.2,
    (Nat.div_le_self _ _).trans h⟩

theorem quotient_le (h : i ≤ R) (ok : 0 < i/j*k ∧ i/j*k ≤ R) :
    (quotient i j k).2 ≤ 128*(R+1)^2 := by
  obtain ⟨_,a,_,b,_⟩ := quotient_operands h ok
  exact (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (show i+j+k+1 ≤ 4*(R+1) by omega) 2)).trans_eq
    (by ring)

def batchRow (n I : ℕ) (t : Loan) :=
  quotient I (price n (batches t.blocks)) (ranks (batches t.blocks))

def edgeRow (n : ℕ) (V : Dots) (t : Loan) (i : Fin 3) :=
  quotient (V i) (t.take i) (Loan.back n t i)

theorem batchRow_eq (n I : ℕ) (t : Loan) :
    (batchRow n I t).1 = issued n I (batches t.blocks) := Nat.mul_comm _ _

theorem edgeRow_eq (n : ℕ) (V : Dots) (t : Loan) (i : Fin 3) :
    (edgeRow n V t i).1 = pay n V t i := rfl

structure Outcome where
  count : ℕ
  widths : Dots
  charge : ℕ

def traverse (n : ℕ) : List Loan → ℕ → Dots → Outcome
  | [], I, V => ⟨I,V,1⟩
  | t::ts, I, V =>
    let c := batchRow n I t
    let x := edgeRow n V t 0
    let y := edgeRow n V t 1
    let z := edgeRow n V t 2
    let next := traverse n ts c.1 (fun i => if i=0 then x.1 else if i=1 then y.1 else z.1)
    ⟨next.count,next.widths,c.2+x.2+y.2+z.2+next.charge⟩

theorem next_side (n : ℕ) (V : Dots) (t : Loan) :
    (fun i : Fin 3 => if i=0 then (edgeRow n V t 0).1 else if i=1 then
      (edgeRow n V t 1).1 else (edgeRow n V t 2).1) = pay n V t := by
  funext i
  fin_cases i <;> rfl

theorem exact_traverse (n : ℕ) (ts : List Loan) (I : ℕ) (V : Dots) :
    (traverse n ts I V).count = run n I (trace ts) ∧
    (traverse n ts I V).widths = roll n V ts := by
  induction ts generalizing I V with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    rw [traverse,next_side,batchRow_eq]
    exact ih _ _

theorem head (h : Safe n R ts I V) : Fits R I V := by
  cases ts
  · exact h
  · exact h.1

theorem price_traverse (h : Safe n R ts I V) :
    (traverse n ts I V).charge ≤ 512*(R+1)^2*ts.length+1 := by
  induction ts generalizing I V with
  | nil => simp [traverse]
  | cons t ts ih =>
    obtain ⟨a,b⟩ := h
    have p := head b
    have e : (batchRow n I t).2 ≤ 128*(R+1)^2 := by
      apply quotient_le a.copies.2
      change 0 < (batchRow n I t).1 ∧ (batchRow n I t).1 ≤ R
      rw [batchRow_eq]
      exact p.copies
    have f : ∀ j, (edgeRow n V t j).2 ≤ 128*(R+1)^2 :=
      fun j => quotient_le (a.side j).2 (p.side j)
    rw [traverse,next_side,batchRow_eq,List.length_cons,Nat.mul_succ]
    dsimp only
    have q := ih b
    have x := f 0
    have y := f 1
    have z := f 2
    omega

def replay (u : Itinerary s 150001 B n d) :=
  traverse n u.ts (seed 150001 n d) (capital 150001 d)

def registerBill (R d : ℕ) := 512*(R+1)^2*(4*d)+1

theorem replay_ok (u : Itinerary s 150001 B n d) (hn : 513≤n) :
    (replay u).count = u.num ∧
    (∀ i, (replay u).widths (index i) = u.width i) ∧
    (replay u).charge ≤ registerBill (resources 150001 n d) d := by
  have k := exact_traverse n u.ts (seed 150001 n d) (capital 150001 d)
  refine ⟨k.1,fun i => congrFun k.2 (index i),?_⟩
  have l : u.ts.length ≤ 4*d := by simpa only [trace,List.length_map] using u.groups
  exact (price_traverse (itinerary u hn)).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ l) _)

end Counters

end ThinMatmul.Aspect.Mesh
