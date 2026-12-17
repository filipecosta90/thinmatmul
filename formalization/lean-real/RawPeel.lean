import RawPeelPlan
import RawRepair

/-! Construct the entire network from the graph and sampler rows.
The term planPrice pays for producing the greedy plan from a mask, in
addition to the existing gate and port prices. -/
set_option maxHeartbeats 600000
namespace ThinMatmul.RawPort.Repair
open Transpose GroupedRect PlainPacket PlainPacket.Computed PacketPeeling
open PacketRecovery RecursivePacket
universe u
variable {K : Type u} [Lean.Grind.CommRing K] {U J : Type} {M H : ℕ}

open Peel Sampler PacketExpansion Cascade.Compile
variable {d D w : ℕ}

def planPrice (M : ℕ) := M*layerPrice M+8
open Poly in
theorem planPrice_poly {f : ℕ → ℕ} (a : Poly f) : Poly (fun N => planPrice (f N)) := by
  have scanPoly {n p : ℕ → ℕ} (u : Poly n) (v : Poly p) : Poly (fun N => scan (n N) (p N)) :=
    (u.mul (v.add (constant 16))).add (constant 8)
  have d := (constant 4).mul a
  have t : Poly (fun N => stride (f N)) := (constant 256).mul (a.add (constant 1))
  have m : Poly (fun N => memPrice (f N)) := scanPoly d t
  have w : Poly (fun N => lookupPrice (f N)) := (((a.mul a).mul t).add (constant 8)).add t
  have l : Poly (fun N => lostPrice (f N)) := (m.add w).add (constant 32)
  have r : Poly (fun N => rowPrice (f N)) :=
    t.add ((constant 2).mul (scanPoly ((constant 96).mul a) (m.add (constant 4))))
  have s : Poly (fun N => seekPrice (f N)) := (scanPoly d ((r.add (l.add t)).add t)).add t
  have h : Poly (fun N => stepPrice (f N)) := ((s.add r).add t).add m
  have y : Poly (fun N => roundPrice (f N)) :=
    ((scanPoly d (l.add t)).add ((d.mul h).add (constant 8))).add
      ((constant 1024).mul (a.add (constant 1)))
  exact (a.mul (((constant 2).mul y).add (constant 32))).add (constant 8)

def prepaid {I O : Type} {N : Network K I O} {q r : ℕ}
    (c : RawCode N q) (k : ℕ) (h : k ≤ r) : RawCode N (q+r) :=
  ⟨c.gates,c.src,c.dst,c.cost+k,c.exact,c.src_ok,c.dst_ok,by
    rw [Nat.mul_add (N.gates.length+1)]
    exact Nat.add_le_add c.bound (h.trans (Nat.le_mul_of_pos_left _ (by omega))),
   fun i => (c.src_fee i).trans (Nat.le_add_right ..),
   fun i => (c.dst_fee i).trans (Nat.le_add_right ..)⟩

def compilePlan (c : Code w) (rows : Encoder.Tables c)
    (sample : ℕ → List (Fin (4*w))) (hs : ∀ p < d, (sample p).length = D)
    (good : ℕ → Bool) (data : Table sample d) (mask : Table good d)
    (hd : 0 < d) (hD : 0 < D) (dd : d ≤ M) (dd' : D ≤ M) (ww : w ≤ M) :
    Address (Greedy.plan c (fun i => decide (i ∈ holes sample d good))) (planPrice M) :=
  (Peel.make c rows ww _ (lostIdx sample hs good data mask hd hD dd dd' ww)).relax
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ ww) _)

def planNetwork (c : Code w) (rows : Encoder.Tables c)
    (sample : ℕ → List (Fin (4*w))) (hs : ∀ p < d, (sample p).length = D)
    (good : ℕ → Bool) (data : Table sample d) (mask : Table good d)
    (hd : 0 < d) (hD : 0 < D) (dd : d ≤ M) (dd' : D ≤ M) (ww : w ≤ M) :
    let q := Greedy.plan c fun i => decide (i ∈ holes sample d good)
    let get := Greedy.pickAt sample hs hd hD good
    RawCode (Computed.repair (K:=K) q get good).val (price M + planPrice M) := by
  let p := compilePlan c rows sample hs good data mask hd hD dd dd' ww
  have work : p.raw.1.cost ≤ 96*w := by rw [p.hit];exact Greedy.plan_cost .. 
  let code := repaired (K:=K) p.raw.1 sample hs good data mask hd hD dd dd' ww work
  let attach (v : Plan w) := RawCode (Computed.repair (K:=K) v
    (Greedy.pickAt sample hs hd hD good) good).val (price M + planPrice M)
  exact (congrArg attach p.hit).mp (prepaid code p.raw.2 p.fee)

open Std
universe v
variable {A : Type v} [Lean.Grind.CommRing A] [LE A] [LT A] [LawfulOrderLT A] [Std.IsLinearOrder A]
    [Lean.Grind.OrderedRing A] [DecidableLE A] {γ R : A}

def paidDecoder (ok : K → Prop) (pos : 0 < γ) (hγ : γ ≤ R) (hd : 0 < d)
    (_up : 2 ≤ M) (bound : 2304*d ≤ M) (good : ℕ → Bool) :
    RawCode (((Computed.construct ok pos hγ hd).2 good).val) (price M + planPrice M) := by
  have h := Greedy.count_spec pos hγ hd
  have z := WeightedScan.packet_size pos hγ h.1 h.2.1 h.2.2.1
  let f := Greedy.format h.1 h.2.1 z.2.1
  have dd : d ≤ M := by omega
  have small := (ScanCost.cutoff_le_iff h.1).mpr (Nat.le_mul_of_pos_right (2304*d) h.1)
  exact planNetwork (K:=K) f.c (Encoder.gather f.c) f.sample f.length good (table f.sample d)
    (table good d) hd z.1 dd (small.trans bound) (f.small.trans dd)

end ThinMatmul.RawPort.Repair
