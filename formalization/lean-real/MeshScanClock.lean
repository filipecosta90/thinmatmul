import MeshEnumerate
import MeshScanAccess

/-! The direction script is produced by the integral discrepancy rule.
Store one triple of scores at each step so that successive tests do
not repeatedly compute a suffix. Each resulting decision can also be
read from the enumerated direction code. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5400
namespace ThinMatmul.Aspect.Mesh
open Scale Straight WordRAM ShortListScale
open Population (ell r)
variable {n d M a b c : ℕ} {ad : Filtered 150001}

namespace Clocks

open IntegerChoice (areaSum opposite account width State)
open MultiState (Leg)
open ThinMatmul.Dyadic (Pair)
open Splits (axes pairs)
open Splits.Mesh (Guard)
open Splits.Mesh.Generate
open GuardCost
variable {p : Pair} {l r₀ : List Pair} {L : ℕ}

def freeze (s : State Leg) : State Leg :=
  let a := s.num .x
  let b := s.num .y
  let c := s.num .z
  {s with num := fun i => match i with | .x => a | .y => b | .z => c}

theorem freeze_eq (s : State Leg) : freeze s = s := by
  obtain ⟨u,v,w⟩ := s
  exact congrArg (fun f => State.mk u f w) (by funext i; cases i <;> rfl)

def timed (D : ℕ) (w : Leg → ℕ) : List Pair → State Leg × ℕ
  | [] => (⟨1,fun _ => 0,fun _ => .x⟩,4)
  | q::ps =>
    let z := timed D w ps
    (freeze (IntegerChoice.apply axes .x D w q z.1),z.2 + 72)

theorem timed_eq (D : ℕ) (w : Leg → ℕ) (l : List Pair) :
    timed D w l = (IntegerChoice.run axes .x D w l,4+72*l.length) := by
  induction l with
  | nil => rfl
  | cons q ps ih =>
    rw [timed,ih,IntegerChoice.run,freeze_eq,List.length_cons,Nat.mul_succ,Nat.add_assoc]
    
def choose (a b c n : ℕ) :=
  timed (areaSum a b c) (opposite a b c) (plan n).1

theorem choose_eq (a b c n : ℕ) :
    (choose a b c n).1.pick = IntegerChoice.script a b c n ∧
    (choose a b c n).2 = 4+72*(pairs n).length := by
  rw [choose,plan_eq,timed_eq]
  exact ⟨rfl,rfl⟩

theorem active (h : Guard a b c n d) :
    (pairs n).length ≤ d ∧ n ≤ d ∧ 1 ≤ d := by
  have len : (pairs n).length ≤ n*r n := Dyadic.steps _ _
  have spare := (Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans h.many
  have large : 0 < r n := Nat.pow_pos (by decide)
  have w : n ≤ d := (Nat.le_mul_of_pos_right n large).trans spare
  exact ⟨len.trans spare,w,(show 1≤n by have := h.big;omega).trans w⟩

theorem budget (h : Guard a b c n d) (e : l++r₀=pairs n) :
    let x := (timed (areaSum a b c) (opposite a b c) r₀).1
    x.scale ≤ 2^(3*d) ∧ ∀ i, (x.num i).natAbs ≤ 2*areaSum a b c*x.scale := by
  rw [timed_eq]
  have z := h.pos.trans_le h.cb
  exact IntegerChoice.stage (IntegerChoice.shape (z.trans_le h.ba) z h.pos)
    .x (by have := h.big;omega) h.many e

theorem operands (h : Guard a b c n d) (e : l++p::r₀=pairs n) (i : Leg) :
    let D := areaSum a b c
    let z := (timed D (opposite a b c) r₀).1
    let j := IntegerChoice.first .x z.num axes
    ((IntegerChoice.width p:ℤ)*z.num i).natAbs ≤ 2*D*2^(3*d) ∧
    (2*(z.scale:ℤ)*((if j=i then (D:ℤ) else 0)-opposite a b c i)).natAbs ≤
      2*D*2^(3*d) := by
  intro D
  rw [timed_eq]
  have z := h.pos.trans_le h.cb
  exact IntegerChoice.products (IntegerChoice.shape (z.trans_le h.ba) z h.pos)
    .x (by have := h.big;omega) h.many e i

theorem loan_bound (h : Guard a b c n d) (s : ℕ) (small : s ≤ 2*d) (i : Leg) :
    account n d s (areaSum a b c) (opposite a b c) i ≤ 100*d+2*d*n := by
  have z := h.pos.trans_le h.cb
  have hm : 4*SingleRun.loan 300000 n ≤ n := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (Nat.zero_le _)
    exact h.tiny.trans (Nat.pow_le_pow_right (by have := h.big; omega) (by decide))
  exact (IntegerChoice.account_size (z.trans_le h.ba) z h.pos n d s i).trans
    (Nat.add_le_add_left (Nat.mul_le_mul small (by omega : SingleRun.loan 300000 n ≤ n)) _)

theorem lane_cost (h : Guard a b c n d) (cap : a ≤ (n+2)^2) :
    2*areaSum a b c*2^(3*d) ≤ 2^lane (n*d) ∧
    100*d+2*d*n ≤ lane (n*d) := by
  have nd := (active h).2
  have dn : n ≤ n*d := Nat.le_mul_of_pos_right _ nd.2
  have dd : d ≤ n*d := Nat.le_mul_of_pos_left _ (by have := h.big;omega)
  have u : Sized (n*d) 2 a := cap.trans (Nat.pow_le_pow_left (by omega) _)
  have v : Sized (n*d) 2 b := le_trans h.ba u
  have w : Sized (n*d) 2 c := le_trans h.cb v
  have price := ((u.times v).plus (v.times w)).plus ((w.times u).more
    (by decide : 2+2 ≤ 2+2+1))
  have one : Sized (n*d) 1 2 := GuardCost.fixed (by decide)
  have cost : 2*areaSum a b c ≤ (n*d+2)^7 := one.times price
  have s : 102*(n*d+2) + (n*d+2)^7 ≤ lane (n*d) := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0<n*d+2) (by decide : 14≤120))
    rw [show (14:ℕ)=7+7 by decide,pow_add]
    have y := Nat.mul_le_mul_left ((n*d+2)^7)
      (Nat.pow_le_pow_left (show 2 ≤ n*d+2 by omega) 7)
    have h₁ : n*d+2 ≤ (n*d+2)^7 := le_self_pow₀ (by omega) (by decide)
    omega
  constructor
  · refine (Nat.mul_le_mul_right _ (show 2*areaSum a b c≤ 2^(2*areaSum a b c) from Nat.lt_two_pow_self.le)).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.mul_assoc 2 d n,Nat.mul_comm d n]
  omega

end Clocks

end ThinMatmul.Aspect.Mesh
