import VectorSchedules
import RegScan
import RegVector
import PowerRegGuard
import StraightStopped

set_option cleanup.letToHave false
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
namespace ThinMatmul.RawPort
open BudgetTransfer
open ShortListScale RealScores WindowPower WeightedScan StoppedList
open GroupedCopies GroupedRect.Combine Layer IntegralList ScanCircuit Transpose
open BoundedBank (Allowed)

universe u
variable {K : Type u} [Lean.Grind.CommRing K]
  {I x y k n q d t P r C D u v : ℕ}

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

variable {e : ℕ} {F : ListForm K (Target I x y k) r e}

structure Vectors (W : Batch F u v) (limit : ℕ) where
  right : RawCode W.right limit
  decode : RawCode W.decode limit
  rightLists : Lists W.right limit
  decodeLists : Lists W.decode limit

def Vectors.widen {W : Batch F u v} {a b : ℕ} (z : Vectors W a) (le : a ≤ b) :
    Vectors W b := ⟨z.right.widen le,z.decode.widen le,
    z.rightLists.widen le,z.decodeLists.widen le⟩

end ThinMatmul.RawPort

namespace ThinMatmul.BudgetTransfer
open RawPort

open ShortListScale RealScores WindowPower WeightedScan StoppedList
open GroupedCopies GroupedRect.Combine Layer IntegralList ScanCircuit Transpose
open BoundedBank (Allowed)

universe u
variable {K : Type u} [Lean.Grind.CommRing K]
  {I x y k n q d t P r C D u v : ℕ}

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))


variable {M : ℕ}
attribute [local instance] decideTuple
namespace StoppedCode
variable (s : StoppedCode K n q d t I x y k C)

structure ReadyVectors (s : StoppedCode K n q d t I x y k C) (limit : ℕ) where
  right : RawCode s.right limit
  decode : RawCode s.decode limit
  inputs : Generated s.right.inputs limit
  outputs : Generated s.decode.outputs limit

def vectors (hn : 513 ≤ n) (hc : 2*(C+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d)
    (left vec : K → Prop)
    (edges : ∀ f ∈ s.fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, left e.2)
    (vr : Allowed vec s.right.gates) (vd : Allowed vec s.decode.gates)
    (bits : ∀ j, vec (s.table.scalar s.fs.length j))
    (ready : s.ReadyVectors (preFee M t)) (count : t ≤ M)
    (small : (s.table.wires s.fs.length).length ≤ M) (room : q ≤ u*v) :
    Vectors (((s.compile hn hc p left vec edges vr vd bits).networks u v room).val)
      (vectorLimit M) := by
  let right := RawPort.Vector.right s.table s.fs.length ready.right small count
  let decode := RawPort.Vector.decode s.table s.fs.length ready.decode small count
  unfold compile
  dsimp (config := {iota := false, proj := false}) only
  generalize PlainPacket.Computed.construct (K:=K) left (rate_pos p) s.upper p.positive.2.1 = packet
  obtain ⟨code,run⟩ := packet
  dsimp only
  generalize Addressed.first (u:=u) s.layout s.fs s.bands s.ports n code
    ((rate_pos p).trans_le s.upper) s.cap s.last (Nat.pos_of_mul_pos_left
      (((phi_bounds hn).1.trans_le p.many).trans_le room)) left edges run = U
  exact ⟨right,decode,
    ⟨ready.inputs.widen (preFee_le_limit count),Generated.ord _⟩,
    ⟨Generated.ord _,ready.outputs.widen (preFee_le_limit count)⟩⟩

end StoppedCode
end ThinMatmul.BudgetTransfer
