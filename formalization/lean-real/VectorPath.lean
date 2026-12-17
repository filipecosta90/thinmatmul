import VectorPower
import VectorSeed
import TraceBudget

/-! Install the vector ports of the already materialised list of paths.
The reads below only use first projections and precomputed scalar
handles. The separate path charge pays for obtaining the scalar values. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 300000
namespace ThinMatmul.RawPort
open Transpose GroupedRect ThinMatmul.RawPort.Vector
open Cascade.Compile (Poly)
universe w
variable {K : Type w} {s t M r : ℕ}

def preFee (M t : ℕ) := powerCost (seedFee M + 16) (digits M) t

def vectorLimit (M : ℕ) := preFee M M + ((M+1)*16) + ((M+1)*32) + 64

theorem vectorLimit_poly {f : ℕ → ℕ} (p : Poly f) : Poly (fun n => vectorLimit (f n)) := by
  have h := Poly.constant
  have a := p.add (h 1)
  have b := ((p.add p).add (h 4)).power 2
  have c := (((((a.power 3).add p).add (h 32)).mul (h 128)).add (h 16))
  have d := ((h 3).mul ((((h 2).add (p.mul b)).add ((h 3).mul b)).add (h 16))).add (h 128)
  exact (((a.mul ((((h 3).mul c).add ((h 6).mul d)).add (h 512))).add
    (a.mul (h 16))).add (a.mul (h 32))).add (h 64)

theorem vectorLimit_mono (h : t ≤ M) : vectorLimit t ≤ vectorLimit M := by
  unfold vectorLimit preFee powerCost seedFee digits oneCost unitCost
  gcongr

namespace Vector
open StoppedList
variable {S U V : Type} {I x y k P a : ℕ}

def diagonal (c : Fin s → K) (small : s ≤ M) :
    RawCode (PathBatch.diagonal c) ((M+1)*32) :=
  let handles := List.ofFn c
  { gates := (List.finRange s).map (fun i : Fin s =>
      .scale (handles[i.val]'(by simp [handles])) i)
    src i := (i,2)
    dst i := (i,2)
    cost := (s+1)*((s+1)*32)
    exact := by simp only [handles,List.getElem_ofFn];rfl
    bound := by
      simp only [PathBatch.diagonal,List.length_map,List.length_finRange]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ small))
    src_ok _ := rfl
    dst_ok _ := rfl
    src_fee _ := by omega
    dst_fee _ := by omega }

variable [Lean.Grind.CommRing K] (F : StoppedList.Data K S I x y k r a P) (n : ℕ)

def pick (small : (F.wires n).length ≤ M) :
    Read (F.origin n) ((M+1)*16) :=
  let table := F.wires n
  { run i := ((table.get i).1,(i.val+1)*16)
    ok _ := rfl
    fee i := Nat.mul_le_mul_right _ ((Nat.succ_le_succ i.isLt.le).trans (Nat.succ_le_succ small)) }

def right {C : Network K U (Fin r)} (p : RawCode C (preFee M t))
    (small : (F.wires n).length ≤ M) (count : t ≤ M) :
    RawCode (PathBatch.right C (F.origin n) (F.scalar n)) (vectorLimit M) :=
  let h := pick F n small
  let q := p.ports (Schedule.fin _) (List.nodup_finRange _) (F.origin n) h.run h.ok h.fee
  let table := F.wires n
  let handle := fun i : Fin table.length =>
    let z := (table.get i).2
    F.active z.depth z.slot * z.coeff
  (directLink q (diagonal handle small) (List.finRange _) rfl).widen (by
    unfold vectorLimit preFee powerCost
    gcongr)

def decode {C : Network K (Fin r) V} (p : RawCode C (preFee M t))
    (small : (F.wires n).length ≤ M) (count : t ≤ M) :
    RawCode (PathBatch.decode C (F.origin n)) (vectorLimit M) :=
  let h := pick F n small
  (p.adjoint.ports (Schedule.fin _) (List.nodup_finRange _) (F.origin n)
    h.run h.ok h.fee).adjoint.widen (by
      have le : preFee M t ≤ preFee M M := by unfold preFee powerCost;gcongr
      unfold vectorLimit
      omega)
end Vector
end ThinMatmul.RawPort
