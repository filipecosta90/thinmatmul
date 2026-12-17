import TiltMeshEmit
import StraightPack
import SeedUpdates

/-! From three concrete arrays per selected order to a single machine
for all issued copies. No choices of algebra programs are used here. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Scale
open SmoothOrders SingleRun IntegralPlain IntegralList GroupedCopies ShortListScale
open Population (ell ell_lower ell_pos)
open GroupedRect.Combine (Batch)
namespace Engine
variable {n I x y k C d : ℕ} {gs : Lists}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

open ChainRows
attribute [local csimp] Runtime.updates

def seedCode (C n d : ℕ) := 2^(2*C*(Population.r n*ell n)*ell n*d)
def capitalCode (C d : ℕ) : PackedBranch.Dots := fun _ => 2^(C*d)
def indexCode : MultiState.Leg → Fin 3
  | .x => 0
  | .y => 1
  | .z => 2
theorem seed_eq : seed = seedCode := rfl
theorem capital_eq : capital = capitalCode := rfl
theorem index_eq : index = indexCode := by funext i; cases i <;> rfl

def refund (n : ℕ) (t : Loan) :=
  PackedBranch.times (PackedBranch.finalDots (n^50) t.blocks t.take)
    (PackedBranch.volume (SingleRun.count n t.blocks)
      (SingleRun.right n (PackedBranch.batches t.blocks)))
theorem refund_eq : Loan.back = refund := rfl
attribute [local csimp] refund_eq

def withdraw (n : ℕ) (V : PackedBranch.Dots) (t : Loan) :=
  PackedBranch.times (PackedFourier.leftover V t.take) (Loan.back n t)
theorem withdraw_eq : Loan.pay = withdraw := rfl
attribute [local csimp] withdraw_eq

def balance (n : ℕ) (V : PackedBranch.Dots) : List Loan → PackedBranch.Dots
  | [] => V
  | t::ts => balance n (Loan.pay n V t) ts

theorem balance_eq : Loan.roll = balance := by
  funext n V ts
  induction ts generalizing V with
  | nil => rfl
  | cons t ts ih => rw [Loan.roll,balance,ih]

attribute [local csimp] balance_eq seed_eq capital_eq index_eq

variable {s : Size} {A : ℕ} (a : Itinerary s C A n d)

def amount {s : Size} {C A n d : ℕ} (a : Itinerary s C A n d) := SingleRun.run n (seed C n d) (Loan.trace a.ts)
def stretch {s : Size} {C A n d : ℕ} (a : Itinerary s C A n d) (i : MultiState.Leg) := Loan.roll n (capital C d) a.ts (index i)
theorem amount_eq : @Itinerary.num = @amount := rfl
theorem stretch_eq : @Itinerary.width = @stretch := rfl
attribute [local csimp] amount_eq stretch_eq

def Deck (hn : 513 ≤ n) : Type 1 :=
  ∀ j : choices n, Layers ((orders hn a.brief).1 j).1 a.num (a.width .y) (a.width .z) (a.width .x)
    (resources C n d) (IntegralAlgebra.BodyColumns.width d) (n^29)
    (resources C n d * expense d^5) (expense d)

def produce (hn : 513 ≤ n) (l : Deck a hn) :
    Straight.Sim a.num (a.width .y) (a.width .z) (a.width .x) :=
  emit (B:=allowed C n d) (moduli n (Loan.trace a.ts))
    (fun j => (l j).supplied.1) (fun j => (l j).supplied.2.val)

theorem sizes (hn : 513 ≤ n) (hd : Φ n ≤ d) :
    a.num*(a.width .y*a.width .z) ≤ resources C n d ∧
    a.num*(a.width .z*a.width .x) ≤ resources C n d ∧
    a.num*(a.width .y*a.width .x) ≤ resources C n d := by
  have z := orders hn a.brief
  exact (a.pack hn hd (z.1 (Select.binary n)) (z.2.1 _)).2

theorem produce_spec (hn : 513 ≤ n) (hd : Φ n ≤ d) (l : Deck a hn) :
    (produce a hn l).SimCorrect ∧
      (produce a hn l).work ≤ resources C n d * expense d^20 := by
  obtain ⟨xy,yk,xk⟩ := sizes a hn hd
  exact emit_work (C:=C) hn hd a.brief (fun j => (l j).supplied.1)
    (fun j => (l j).supplied.2.val) (fun j => (l j).supplied.2.property) xy yk xk

def unit (hn : 513 ≤ n) (hd : Φ n ≤ d) (l : Deck a hn) :
    Independent s C ((A:ℝ)+3*C+100000) n d := by
  obtain ⟨good,bill⟩ := produce_spec a hn hd l
  have fee : (A:ℝ)*d ≤ ((A:ℝ)+3*C+100000)*d :=
    mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) C]) (by positivity)
  refine ⟨a.num,a.width,produce a hn l,good,?_,?_,?_,?_⟩
  · exact (exp_mono (sub_le_sub_left fee _)).trans a.issued
  · intro i
    exact (exp_mono (sub_le_sub_left fee _)).trans (a.low i)
  · intro i
    exact (a.high i).trans (exp_mono (add_le_add_right fee _))
  · exact ((Nat.cast_le.mpr bill).trans (resources_bound n d C)).trans
      (exp_mono (add_le_add_right
        (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) A]) (by positivity)) _))

end Engine
end ThinMatmul.Aspect.Scale
