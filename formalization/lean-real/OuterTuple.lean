import OuterTag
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


def extent (n B : ℕ) := n^100+n^6+B+64

def per (u : ℕ) := sameFee u + 32

def control (n B : ℕ) := 20 * extent n B * per (extent n B)

theorem per_le {u : ℕ} (hu : 64 ≤ u) : per u ≤ 40*u^2 := by
  unfold per sameFee
  nlinarith

theorem control_le (n B : ℕ) : control n B+4 ≤ margin n B := by
  let u := extent n B
  have hu : 64 ≤ u := by unfold u extent;omega
  have p := per_le hu
  have z : u^3 ≤ u^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have b : 1 ≤ u^3 := Nat.pow_pos (by omega)
  change 20*u*per u+4 ≤ 1024*u^6
  nlinarith only [Nat.mul_le_mul_left (20*u) p,z,b]

theorem threshold (hn : 513 ≤ n) : boundTriple n ≤ extent n B := by
  have le : n^2 ≤ n^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have : 8*n+3 ≤ n^2 := by nlinarith
  unfold boundTriple extent
  omega

theorem same_le {b c : ℕ} (e : b ≤ c) : sameFee b ≤ sameFee c := by
  unfold sameFee
  gcongr

theorem triple_le (hn : 513 ≤ n) : slotCharge n ≤ 3*per (extent n B) := by
  have e := same_le (threshold (B:=B) hn)
  unfold slotCharge per
  omega

theorem sides {a b : ℕ} (x : 0 < a*b) (y : a*b ≤ B) : a ≤ B ∧ b ≤ B :=
  ⟨(Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left x)).trans y,
    (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right x)).trans y⟩

theorem fees (h : d ≤ extent n B) (e : B ≤ extent n B) :
    2+d*(sameFee B+8) ≤ 2*extent n B*per (extent n B) := by
  have q := same_le e
  have z := Nat.mul_le_mul h (show sameFee B + 8 ≤ per (extent n B) by unfold per;omega)
  have g : 2 ≤ extent n B*per (extent n B) := (show 2 ≤ per (extent n B) by unfold per;omega).trans
    (Nat.le_mul_of_pos_left _ (by unfold extent;omega))
  rw [Nat.mul_assoc]
  omega

def wireCompare (P : Dimensions) (small : d ≤ extent n B)
    (pos : 0 < (wires P d).length) (sz : (wires P d).length ≤ B) :
    Compare (wires P d) (6*extent n B*per (extent n B)+16) := by
  simp only [wires,cross_length] at pos sz
  have h := sides pos sz
  have k := sides (Nat.pos_of_mul_pos_left pos) h.2
  let a := coordCheck _ B d h.1
  let b := coordCheck _ B d k.1
  let c := coordCheck _ B d k.2
  refine (a.pair (b.pair c)).weaken ?_
  have led := fees small (show B ≤ extent n B by unfold extent;omega)
  rw [Nat.mul_assoc] at led
  rw [Nat.mul_assoc 6]
  omega

def wireTest (hn : 513 ≤ n) (hl : l.length ≤ n^6)
    (hm : mass l ≤ n^100) (P : Dimensions) (h : d ≤ mass l)
    (pos : 0 < (cross (tags (radix n) l) (wires P d)).length)
    (sz : (cross (tags (radix n) l) (wires P d)).length ≤ B)
    (copies : I ≤ B) :
    let slots := cross (tags (radix n) l) (wires P d)
    Compare (cross (List.finRange (I/slots.length)) slots) (control n B) := by
  intro slots
  rw [cross_length] at pos sz
  let a := Compare.fin ((Nat.div_le_self I slots.length).trans copies)
  let b := tagCheck hn l
  let c := wireCompare (n:=n) (d:=d) P (h.trans (hm.trans (by unfold extent;omega)))
    (Nat.pos_of_mul_pos_left pos) (sides pos sz).2
  refine (a.pair (b.pair c)).weaken ?_
  have e : B ≤ extent n B := by unfold extent;omega
  have s := (same_le e).trans (Nat.le_add_right _ 32)
  have f : per (extent n B) ≤ extent n B*per (extent n B) :=
    Nat.le_mul_of_pos_left _ (by unfold extent;omega)
  have r := Nat.mul_le_mul (show l.length ≤ extent n B by unfold extent;omega)
    (triple_le (B:=B) hn)
  rw [Nat.mul_left_comm] at r
  change sameFee B ≤ per (extent n B) at s
  have t : 32 ≤ per (extent n B) := by unfold per;omega
  unfold control
  rw [Nat.mul_assoc 6,Nat.mul_assoc 20]
  omega
end ThinMatmul.ChainRows.Prefix.Outer
