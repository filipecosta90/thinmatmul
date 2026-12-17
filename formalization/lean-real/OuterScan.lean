import OuterPaid
import PlaceWireRoom
import PlaceWireCost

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

/-- A comparison receives two indices from the indicated ordered list. -/
structure Compare (xs : List X) (fee : ℕ) where
  run : X → X → Bill Bool
  law : ∀ x y, (run x y).out = true ↔ x = y
  price : ∀ x ∈ xs, ∀ y ∈ xs, (run x y).fee ≤ fee

def Compare.weaken {xs : List X} (p : Compare xs N) (e : N ≤ B) : Compare xs B :=
  ⟨p.run,p.law,fun x h y g => (p.price x h y g).trans e⟩

def Compare.pair (p : Compare xs N) (q : Compare ys B) :
    Compare (PackedDigit.cross xs ys) (N+B+8) where
  run x y :=
    let a := p.run x.1 y.1
    let b := q.run x.2 y.2
    ⟨a.out && b.out,a.fee+b.fee+8⟩
  law x y := by simp only [Bool.and_eq_true,p.law,q.law,Prod.ext_iff]
  price x h y g := by
    have h₁ := MultiTensor.member h
    have h₂ := MultiTensor.member g
    exact Nat.add_le_add_right
      (Nat.add_le_add (p.price _ h₁.1 _ h₂.1) (q.price _ h₁.2 _ h₂.2)) _

def Compare.fin (h : N ≤ B) : Compare (List.finRange N) (sameFee B) where
  run x y := ⟨(sameNat x.val y.val).value,(sameNat x.val y.val).bits⟩
  law x y := by simp only [sameNat,decide_eq_true_eq,Fin.ext_iff]
  price x _ y _ := same_cost ((Nat.log2_le_self _).trans (x.isLt.le.trans h))
    ((Nat.log2_le_self _).trans (y.isLt.le.trans h))

def runRank (eq : X → X → Bill Bool) (x : X) : List X → Bill ℕ
  | [] => ⟨0,1⟩
  | y::ys =>
    let t := eq x y
    if t.out then ⟨0,t.fee+4⟩
    else let b := runRank eq x ys; ⟨b.out+1,b.fee+t.fee+4⟩

theorem scan [DecidableEq X] (p : Compare xs N) (x : X) (hx : x ∈ xs)
    (l : List X) (sub : l ⊆ xs) (le : N+4 ≤ B) :
    (runRank p.run x l).out = (rank x l).out ∧
    (runRank p.run x l).fee ≤ B*(rank x l).fee := by
  induction l with
  | nil => simp [runRank,rank];omega
  | cons y l ih =>
    have k := p.price x hx y (sub List.mem_cons_self)
    have ok := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    by_cases h : x = y
    · subst y; simp [runRank,rank,p.law]; omega
    · simp [runRank,rank,p.law,h,Nat.mul_add,ok.1]; omega

theorem rank_bits [DecidableEq X] (p : Compare xs N) (x : X) (hx : x ∈ xs)
    (le : N+4 ≤ B) :
    (runRank p.run x xs).out = xs.idxOf x ∧
    (runRank p.run x xs).fee ≤ B*(rank x xs).fee := by
  have s := scan p x hx xs (fun _ h => h) le
  exact ⟨s.1.trans (rank_ok ..).1,s.2⟩
end ThinMatmul.ChainRows.Prefix.Outer
