import RegSketch

set_option maxHeartbeats 300000
namespace ThinMatmul.WireNames
open Lean.Grind Transpose GroupedRect PlainPacket PlainPacket.Computed PacketPeeling
open PacketRecovery RecursivePacket
universe u
variable {K : Type u} [Lean.Grind.CommRing K] {U I J : Type} {w d D : Nat}

variable {M : Nat} (up : 2 ≤ M)
include up

def difference (A : Bank K U) (a b : (U → K) → K)
    (ha : Has A a) (hb : Has A b) (h : bounded M A.N) :
    bounded M (sub A a b ha hb).after.N :=
  graft up h (D:=subtract K) ⟨⟨false⟩,⟨.bool, by change 1 ≤ 1+10; decide,up⟩⟩ _

def subtracts (A : Bank K U) (a : (U → K) → K) (X : (U → K) → I → K)
    (ha : Has A a) (hx : ∀ i, Has A (fun x => X x i)) (l : List I) (h : bounded M A.N) :
    bounded M (Computed.subtract_list A a X ha hx l).after.N := by
  match l with
  | [] => rw [Computed.subtract_list]; exact h
  | i::l =>
    rw [Computed.subtract_list]
    exact difference up _ _ _ _ _ (subtracts A a X ha hx l h)

def repairs [DecidableEq I] (A : Bank K U) (steps : List (Repair I J))
    (X : (U → K) → I → K) (Z : (U → K) → J → K)
    (hx : ∀ i, Has A (fun x => X x i)) (hz : ∀ j, Has A (fun x => Z x j))
    (h : bounded M A.N) : bounded M (Computed.run A steps X Z hx hz).after.N := by
  match steps with
  | [] => rw [Computed.run]; exact h
  | r::steps =>
    rw [Computed.run]
    exact repairs _ steps _ _ _ _ (subtracts up _ _ _ _ _ _ h)

def plans {w : Nat} (A : Bank K U) (p : Plan w) (X : (U → K) → Fin (4*w) → K)
    (hx : ∀ i, Has A (fun x => X x i)) (h : bounded M A.N) :
    bounded M (Computed.plan A p X hx).after.N := by
  match w, p with
  | _, .one => rw [Computed.plan]; exact h
  | _, .join y p x =>
    rw [Computed.plan]
    exact repairs up _ _ _ _ _ _ (plans _ p _ _ (repairs up _ _ _ _ _ _ h))

def repaired (hd : d ≤ M) (hD : D ≤ M) (pd : 0 < d) (pD : 0 < D) (p : Plan w) (pick : Fin (4*w) → Symbol d D) (good : Nat → Bool) :
    appendable M (Computed.repair (K:=K) p pick good).1 := by
  exact ⟨⟨(⟨0,pd⟩,⟨0,pD⟩)⟩,plans up (beginBank K d D) p (fun x => masked good x ∘ pick)
    (fun i => masked_input good (pick i)) (((Labels.ordinal hd).pair (.ordinal hD)).plus (.zero M) up |>.extend (by omega))⟩

section
open Std Sampler PacketExpansion
universe v
variable {A : Type v} [Lean.Grind.CommRing A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
    [Lean.Grind.OrderedRing A] [DecidableLE A] {γ R : A}

def decoder (ok : K → Prop) (pos : 0 < γ) (hγ : γ ≤ R) (hd : 0 < d)
    (bound : 2304*d ≤ M) (good : Nat → Bool) :
    appendable M (((Computed.construct ok pos hγ hd).2 good).val) := by
  have h := Greedy.count_spec pos hγ hd
  have z := WeightedScan.packet_size pos hγ h.1 h.2.1 h.2.2.1
  let f := Greedy.format h.1 h.2.1 z.2.1
  have pd : 0 < ScanCost.cutoff (2304*d) (Greedy.count γ R d) := by
    by_contra le
    have e := (ScanCost.cutoff_le_iff h.1).mp (Nat.le_of_not_gt le)
    omega
  have small := (ScanCost.cutoff_le_iff h.1).mpr (Nat.le_mul_of_pos_right (2304*d) h.1)
  exact repaired (K:=K) up (by omega) (small.trans bound) hd pd (Greedy.plan f.c (fun i => decide (i ∈ holes f.sample d good)))
    (Greedy.pickAt f.sample f.length hd z.1 good) good

end
end ThinMatmul.WireNames
