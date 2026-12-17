import RawEncoderProgram
import RawRepair

/-! The costed finite compiler for the sampled adder. A call to the
final selector is linear in the prices of its components. Constructing
the adder from the chosen graph rows uses at most the square of that
price. Packet tests and choosing the graph rows precede this step. -/
set_option maxHeartbeats 600000
namespace ThinMatmul.RawPort.Repair
open Transpose GroupedRect PlainPacket PlainPacket.Computed PacketPeeling
open PacketRecovery RecursivePacket
universe u
variable {K : Type u} [Lean.Grind.CommRing K] {U J : Type} {M H : ℕ}

open Cascade.Compile Sampler Std
variable {d D w : ℕ}

def encoderPrice (M : ℕ) := M*Encoder.frame M + 16*(M+1) + 256*(96*M+1)
open Poly in
theorem encoderPrice_poly {f : ℕ → ℕ} (p : Poly f) :
    Poly (fun N => encoderPrice (f N)) := by
  have t : Poly (fun N => Encoder.tick (f N)) := (constant 131072).mul (p.add (constant 1))
  have u : Poly (fun N => Encoder.frame (f N)) :=
    (((constant 512).mul p).add (constant 16)).mul t
  exact ((p.mul u).add ((constant 16).mul (p.add (constant 1)))).add
    ((constant 256).mul (((constant 96).mul p).add (constant 1)))

def sampled (c : Code w) (rows : Encoder.Tables c)
    (sample : ℕ → List (Fin (4*w))) (hs : ∀ i < d, (sample i).length = D)
    (data : Table sample d) (ww : w ≤ M) (dd : d ≤ M) (dd' : D ≤ M) :
    Encoder.Engine (c.sampled sample hs) (encoderPrice M) := by
  let r : ∀ i, Read (position sample hs i) (16*(M+1)) := fun i =>
    let p := sampleAt sample hs data i dd dd'
    ⟨p.raw,p.hit,p.fee⟩
  let g := Encoder.materialize c rows ww
  refine (g.wired (position sample hs) r).widen ?_
  have := c.compile_cost.trans c.additions_le
  have := Nat.mul_le_mul_right (Encoder.frame M) ww
  unfold encoderPrice
  omega

universe v
variable {A : Type v} [Lean.Grind.CommRing A] [LE A] [LT A] [LawfulOrderLT A]
    [Std.IsLinearOrder A] [Lean.Grind.OrderedRing A] [DecidableLE A] {γ R : A}

def engine (ok : K → Prop) (pos : 0 < γ) (hγ : γ ≤ R) (hd : 0 < d)
    (_up : 2 ≤ M) (bound : 2304*d ≤ M) :
    Encoder.Engine (Computed.construct ok pos hγ hd).1.E (encoderPrice M) := by
  have h := Greedy.count_spec pos hγ hd
  have z := WeightedScan.packet_size pos hγ h.1 h.2.1 h.2.2.1
  let f := Greedy.format h.1 h.2.1 z.2.1
  have dd : d ≤ M := by omega
  have small := (ScanCost.cutoff_le_iff h.1).mpr (Nat.le_mul_of_pos_right (2304*d) h.1)
  exact sampled f.c (Encoder.gather f.c) f.sample f.length (table f.sample d)
    (f.small.trans dd) dd (small.trans bound)

def encoder (ok : K → Prop) (pos : 0 < γ) (hγ : γ ≤ R) (hd : 0 < d)
    (up : 2 ≤ M) (bound : 2304*d ≤ M) :
    Terminal (encoderPrice M) (Computed.construct ok pos hγ hd).1.E := by
  let x := engine ok pos hγ hd up bound
  exact (congrArg (Terminal (encoderPrice M)) x.hit).mp x.last

end ThinMatmul.RawPort.Repair
