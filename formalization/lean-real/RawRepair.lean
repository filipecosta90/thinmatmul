import RawRepairPlan
import RawRepairPick
import TraceBudget

/-! Costed decoder addresses. Greedy search provides a plan, the packet
rows and the mask. The generator below reads only finite tables of these
data and generates the exact same gate operands and public ports as the
ordinary repair implementation, including on unsuccessful masks. -/
set_option maxHeartbeats 600000
namespace ThinMatmul.RawPort.Repair
open Transpose GroupedRect PlainPacket PlainPacket.Computed PacketPeeling
open PacketRecovery RecursivePacket
universe u
variable {K : Type u} [Lean.Grind.CommRing K] {U J : Type} {M H : ℕ}

open Sampler PacketExpansion Cascade.Compile
variable {d D w : ℕ}

def beginCode (K : Type u) [Lean.Grind.CommRing K] (d D : ℕ) :
    RawCode (beginBank K d D).N 8 :=
  ⟨[],fun i => (.inl i,4),fun i => (i,4),0,rfl,fun _ => rfl,fun _ => rfl,
    Nat.zero_le _,fun _ => by change 4 ≤ 8;decide,fun _ => by change 4 ≤ 8;decide⟩

def ceiling (M : ℕ) := lookupPrice M + stride M * (100*M)
def price (M : ℕ) := spent 8 (ceiling M) (100*M) + ceiling M

open Poly in
theorem price_poly {f : ℕ → ℕ} (p : Poly f) : Poly (fun N => price (f N)) := by
  have u : Poly (fun N => stride (f N)) := (constant 256).mul (p.add (constant 1))
  have q : Poly (fun N => lookupPrice (f N)) :=
    (((p.mul p).mul u).add (constant 8)).add u
  have m := (constant 100).mul p
  have h : Poly (fun N => ceiling (f N)) := q.add (u.mul m)
  exact ((constant 8).add (m.mul (h.add (constant 128)))).add h

def repaired (p : Plan w) (sample : ℕ → List (Fin (4*w)))
    (hs : ∀ i < d, (sample i).length = D) (good : ℕ → Bool)
    (data : Table sample d) (mask : Table good d)
    (hd : 0 < d) (hD : 0 < D) (dd : d ≤ M) (dd' : D ≤ M) (ww : w ≤ M)
    (cost : p.cost ≤ 96*w) :
    RawCode (Computed.repair (K:=K) p (Greedy.pickAt sample hs hd hD good) good).val (price M) := by
  have z : span p ≤ 100*M := by unfold span;omega
  have room : lookupPrice M + stride M*span p ≤ ceiling M :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ z) _
  let pick := Greedy.pickAt sample hs hd hD good
  let a := Computed.plan (beginBank K d D) p (fun x => masked good x ∘ pick)
    (fun i => masked_input good (pick i))
  let b := plans (beginBank K d D) p (fun x => masked good x ∘ pick)
    (fun i => masked_input good (pick i)) (beginCode K d D)
    (fun i => lookup sample hs good data mask i hd hD dd dd' ww) ww room
  let v := b.1.code.ports (Schedule.fin w) (List.nodup_finRange _) (fun i => (a.out i).val)
    (fun i => (b.2 i).raw) (fun i => (b.2 i).hit) (fun i => (b.2 i).fee)
  exact v.widen (Nat.add_le_add (spent_mono _ _ z) room)

section
open Std 
universe v
variable {A : Type v} [Lean.Grind.CommRing A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
    [Lean.Grind.OrderedRing A] [DecidableLE A] {γ R : A}

def decoder (ok : K → Prop) (pos : 0 < γ) (hγ : γ ≤ R) (hd : 0 < d)
    (_up : 2 ≤ M) (bound : 2304*d ≤ M) (good : ℕ → Bool) :
    RawCode (((Computed.construct ok pos hγ hd).2 good).val) (price M) := by
  have h := Greedy.count_spec pos hγ hd
  have z := WeightedScan.packet_size pos hγ h.1 h.2.1 h.2.2.1
  let f := Greedy.format h.1 h.2.1 z.2.1
  have dd : d ≤ M := by omega
  have small := (ScanCost.cutoff_le_iff h.1).mpr (Nat.le_mul_of_pos_right (2304*d) h.1)
  let lost := fun i => decide (i ∈ holes f.sample d good)
  exact repaired (K:=K) (Greedy.plan f.c lost) f.sample f.length good (table f.sample d)
    (table good d) hd z.1 dd (small.trans bound) (f.small.trans dd) (Greedy.plan_cost f.c lost)

end
end ThinMatmul.RawPort.Repair
