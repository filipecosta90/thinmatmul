import OuterTuple
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
set_option cleanup.letToHave false
namespace ThinMatmul.ChainRows.Prefix.Outer
open IntegralAlgebra
open IntegralAlgebra.VectorBranch (On Fixed Selected)
open IntegralAlgebra.Initial.Replay.GradeMeter (Bill)
open PackedHistory (History Batch)
open PackedBranch (Job batches)
open HistoryCost
open SingleRun (ranks)
open Cascade.Compile (Poly)
variable {A X Y Z U S : Type} {N B H I d m r n t R K w v : ℕ}
  {xs : List X} {ys : List Y} {l : List Batch} {bs : List (List Job)}

open HistoryCost.WireCost
open PackedDigit (cross cross_length)
open MultiState (schedule Coord)
open PackedRestriction (Eval points Wire wires tags Tag Dimensions)
open SingleRun (radix)

variable {f : Fin t → ℕ}

def coordinate (I w v : ℕ) (f : Fin t → ℕ) :
    Compare (keys (schedule I w v f)).entries
      (equalFee t (schedule I w v f).length.log2) where
  run x y := ⟨(equal x.val y.val).value,(equal x.val y.val).bits⟩
  law x y := (equal_ok x.val y.val).trans Subtype.ext_iff.symm
  price x _ y _ := equal_cost (small_of_mem x.property) (small_of_mem y.property)

theorem size_eq {k : ℕ} (small : t ≤ 2*extent n B) (hk : k ≤ B) :
    equalFee t k.log2 ≤ 6*extent n B * per (extent n B) := by
  have h : k.log2 ≤ extent n B := (Nat.log2_le_self _).trans (hk.trans (by unfold extent;omega))
  let q := per (extent n B)
  have b : sameFee k.log2+8 ≤ q := by unfold q per;have := same_le h;omega
  have c := Nat.mul_le_mul small b
  have d : q ≤ extent n B*q := Nat.le_mul_of_pos_left _ (by unfold extent;omega)
  have p : 32 ≤ q := by unfold q per;omega
  unfold equalFee
  change _ ≤ 6 * extent n B * q
  rw [Nat.mul_assoc 2] at c
  rw [Nat.mul_assoc 6]
  omega

def rowCompare (small : t ≤ 2*extent n B)
    (size : H*(schedule I w v f).length ≤ B) :
    Compare ((Schedule.fin H).pair (keys (schedule I w v f))).entries (control n B) := by
  by_cases h : 0 < H*(schedule I w v f).length
  · obtain ⟨x,y⟩ := sides h size
    refine ((Compare.fin x).pair (coordinate ..)).weaken ?_
    have p : 32 ≤ per (extent n B) := Nat.le_add_left _ _
    have q : per (extent n B) ≤ extent n B*per (extent n B) :=
      Nat.le_mul_of_pos_left _ (by unfold extent;omega)
    have b : sameFee B ≤ per (extent n B) :=
      (same_le (by unfold extent;omega : B ≤ extent n B)).trans (Nat.le_add_right ..)
    have r := size_eq small y
    rw [Nat.mul_assoc 6] at r
    unfold control
    rw [Nat.mul_assoc 20]
    omega
  · have bad (x : Fin H × On (schedule I w v f)) : False :=
      h (Nat.mul_pos (Nat.zero_lt_of_lt x.1.isLt) (List.length_pos_of_mem x.2.property))
    exact ⟨fun x _ => (bad x).elim,fun x _ => (bad x).elim,fun x _ _ _ => (bad x).elim⟩

theorem hist_amount (e : height l ≤ extent n B) :
    (8*height l+2)*(2*height l+1)^2 ≤ 10*extent n B*per (extent n B) := by
  have e₁ : 8*height l+2 ≤ 10*extent n B := by unfold extent at *;omega
  apply Nat.mul_le_mul e₁
  refine (Nat.pow_le_pow_left (by omega : 2*height l+1 ≤ extent n B+extent n B+8) 2).trans ?_
  unfold per sameFee
  omega

def historyCompare (x : History l) (small : t ≤ 2*extent n B)
    (size : (schedule I w v f).length ≤ B) (e : height l ≤ extent n B) :
    Compare (columns x (schedule I w v f)).entries (control n B) where
  run a b := ⟨(pairEq a b).value,(pairEq a b).bits⟩
  law a b := pairEq_ok a b
  price a _ b _ := by
    apply (pairEq_cost a b).trans
    have h := hist_amount e
    have c := size_eq small size
    rw [Nat.mul_assoc 10] at h
    rw [Nat.mul_assoc 6] at c
    have p : 32 ≤ per (extent n B) := Nat.le_add_left _ _
    have q : per (extent n B) ≤ extent n B*per (extent n B) :=
      Nat.le_mul_of_pos_left _ (by unfold extent;omega)
    unfold control
    rw [Nat.mul_assoc 20]
    omega
end ThinMatmul.ChainRows.Prefix.Outer
