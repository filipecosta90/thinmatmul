import StraightSourceDebitBase

set_option maxHeartbeats 300000
namespace ThinMatmul.SourceDebit
open Lean.Grind Transpose GroupedRect PlainPacket PlainPacket.Computed PacketPeeling
open PacketRecovery RecursivePacket
universe u
variable {K : Type u} [Lean.Grind.CommRing K] {U I J : Type} {w d D : Nat}

theorem difference (A : Bank K U) (a b : (U → K) → K)
    (ha : Has A a) (hb : Has A b) (h : compact A.N) :
    compact (sub A a b ha hb).after.N :=
  graft h (show compact (subtract K) from by change 1 ≤ 2; decide) _

theorem subtracts (A : Bank K U) (a : (U → K) → K) (X : (U → K) → I → K)
    (ha : Has A a) (hx : ∀ i, Has A (fun x => X x i)) (l : List I) (h : compact A.N) :
    compact (Computed.subtract_list A a X ha hx l).after.N := by
  induction l with
  | nil => rw [Computed.subtract_list]; exact h
  | cons i l ih =>
    rw [Computed.subtract_list]
    exact difference _ _ _ _ _ ih

theorem repairs [DecidableEq I] (A : Bank K U) (steps : List (Repair I J))
    (X : (U → K) → I → K) (Z : (U → K) → J → K)
    (hx : ∀ i, Has A (fun x => X x i)) (hz : ∀ j, Has A (fun x => Z x j))
    (h : compact A.N) : compact (Computed.run A steps X Z hx hz).after.N := by
  induction steps generalizing A X with
  | nil => rw [Computed.run]; exact h
  | cons r steps ih =>
    rw [Computed.run]
    exact ih _ _ _ _ (subtracts _ _ _ _ _ _ h)

theorem plans (A : Bank K U) (p : Plan w) (X : (U → K) → Fin (4*w) → K)
    (hx : ∀ i, Has A (fun x => X x i)) (h : compact A.N) :
    compact (Computed.plan A p X hx).after.N := by
  induction p generalizing A with
  | one => rw [Computed.plan]; exact h
  | join y p x ih =>
    rw [Computed.plan]
    exact repairs _ _ _ _ _ _ (ih _ _ _ (repairs _ _ _ _ _ _ h))

theorem repaired (p : Plan w) (pick : Fin (4*w) → Symbol d D) (good : Nat → Bool) :
    compact (Computed.repair (K:=K) p pick good).1 := by
  exact ports (plans (beginBank K d D) p (fun x => masked good x ∘ pick)
    (fun i => masked_input good (pick i)) (Nat.le_refl 0)) _ _ _

section
open Std Sampler PacketExpansion
universe v
variable {A : Type v} [CommRing A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
    [OrderedRing A] [DecidableLE A] {γ R : A}

theorem decoder (ok : K → Prop) (pos : 0 < γ) (hγ : γ ≤ R) (hd : 0 < d)
    (good : Nat → Bool) :
    compact (((Computed.construct ok pos hγ hd).2 good).val) := by
  have h := Greedy.count_spec pos hγ hd
  have z := WeightedScan.packet_size pos hγ h.1 h.2.1 h.2.2.1
  let f := Greedy.format h.1 h.2.1 z.2.1
  exact repaired (K:=K) (Greedy.plan f.c (fun i => decide (i ∈ holes f.sample d good)))
    (Greedy.pickAt f.sample f.length hd z.1 good) good

end
end ThinMatmul.SourceDebit
