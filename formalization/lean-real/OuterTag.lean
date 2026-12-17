import OuterScan
set_option autoImplicit false
set_option maxHeartbeats 140000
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

def Compare.mono {ys : List X} (h : xs ⊆ ys) (p : Compare ys N) : Compare xs N :=
  ⟨p.run,p.law,fun x hx y hy => p.price x (h hx) y (h hy)⟩

def atom : Compare [()] 2 := ⟨fun _ _ => ⟨true,2⟩,by simp,by simp⟩

def intTest (x y : ℤ) : Bill Bool :=
  ⟨decide (x = y), (sameNat x.natAbs y.natAbs).bits + 2⟩

def boundTriple (n : ℕ) := 8*n+3

theorem digitWidth (hn : 513 ≤ n) (x : ℤ)
    (h : x ∈ PackedDigit.interval 0 (PackedDigit.Sum.modulus (radix n))) :
    x.natAbs.log2 ≤ boundTriple n := by
  have g := PackedDigit.mem_interval.mp h
  have a : x.natAbs ≤ PackedDigit.Sum.modulus (radix n) := by omega
  have e := Population.ell_small (show 257 ≤ n by omega)
  apply log_le
  refine a.trans ?_
  rw [PackedDigit.Sum.modulus,radix,← pow_mul,show (8:ℕ) = 2^3 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold boundTriple;omega)

def residue (hn : 513 ≤ n) :
    Compare (PackedDigit.interval 0 (PackedDigit.Sum.modulus (radix n)))
      (sameFee (boundTriple n)+2) := {
  run := intTest
  law := by simp [intTest]
  price := fun x h y g => Nat.add_le_add_right
    (same_cost (digitWidth hn _ h) (digitWidth hn _ g)) _ }

def slotCharge (n : ℕ) := 3*(sameFee (boundTriple n)+2)+24

def Compare.filtered (p : Compare xs N) (f : X → Bool) : Compare (xs.filter f) N :=
  Compare.mono (xs:=xs.filter f) (ys:=xs) (fun _ h => (List.mem_filter.mp h).1) p

def triples (hn : 513 ≤ n) :
    Compare (PackedDigit.Sum.schedule (radix n)) (3*(sameFee (boundTriple n)+2)+16) :=
  let e := residue hn
  ((e.pair (e.pair e)).filtered (PackedDigit.Sum.check (radix n))).weaken (by omega)

def tagCheck (hn : 513 ≤ n) :
    (l : List Batch) → Compare (tags (radix n) l) (2+l.length*slotCharge n)
  | [] => by rw [List.length_nil,Nat.zero_mul,Nat.add_zero]; exact atom
  | b::l => ((triples hn).pair (tagCheck hn l)).weaken
      (by rw [List.length_cons,Nat.succ_mul l.length]; unfold slotCharge; omega)

def coordCheck (P : ℕ → ℕ) (B : ℕ) :
    (d : ℕ) → (points P d).length ≤ B → Compare (points P d) (2+d*(sameFee B+8))
  | 0,_ => by rw [Nat.zero_mul,Nat.add_zero]; exact atom
  | d+1,h => by
     simp only [points,cross_length,List.length_finRange] at h
     by_cases a : 0 < (points P d).length
     · by_cases b : 0 < P d
       · have b₁ := (Nat.le_mul_of_pos_right _ b).trans h
         have b₂ := (Nat.le_mul_of_pos_left _ a).trans h
         exact ((coordCheck P B d b₁).pair (Compare.fin b₂)).weaken
           (by rw [Nat.succ_mul];omega)
       · have h' : P d = 0 := by omega
         exact ⟨fun x _ => False.elim (by have := x.2.isLt; omega),
           fun x _ => False.elim (by have := x.2.isLt; omega),
           fun x _ _ _ => False.elim (by have := x.2.isLt; omega)⟩
     · have ne : ∀ x : Eval P (d+1), False := by
         intro x
         exact a (List.length_pos_of_mem (PackedReserve.points_all P d x.1))
       exact ⟨fun x _ => (ne x).elim, fun x _ => (ne x).elim, fun x _ _ _ => (ne x).elim⟩
end ThinMatmul.ChainRows.Prefix.Outer
