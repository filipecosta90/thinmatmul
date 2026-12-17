import RegScan
import RegVector
import PowerRegGuard
import StraightStopped

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer
open ShortListScale RealScores WindowPower WeightedScan StoppedList
open GroupedCopies GroupedRect.Combine Layer IntegralList ScanCircuit Transpose
open BoundedBank (Allowed)
open ThinMatmul.WireNames
universe u
variable {K : Type u} [Lean.Grind.CommRing K]
  {I x y k n q d t P r C D u v : ℕ}

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

variable {e : ℕ} {F : ListForm K (Target I x y k) r e}

structure NamedRaw (M t : ℕ) (W : Batch F u v) where
  left : bounded M W.first
  right : Labels M (7*t+4) W.right.Reg
  out : Labels M (7*t+3) W.decode.Reg

variable {M : ℕ}

attribute [local instance] decideTuple

namespace StoppedCode
variable (s : StoppedCode K n q d t I x y k C)

private theorem unpackPorts (hn : 513 ≤ n) (hc : 2*(C+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d)
    (left vec : K → Prop)
    (edges : ∀ f ∈ s.fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, left e.2)
    (vr : Allowed vec s.right.gates) (vd : Allowed vec s.decode.gates)
    (bits : ∀ j, vec (s.table.scalar s.fs.length j))
    (room : q ≤ u*v) :
    let c := PlainPacket.Computed.construct (K:=K) left (rate_pos p) s.upper p.positive.2.1
    let Y := (Addressed.first (u:=u) s.layout s.fs s.bands s.ports n c.1
      ((rate_pos p).trans_le s.upper) s.cap s.last (Nat.pos_of_mul_pos_left
        (((phi_bounds hn).1.trans_le p.many).trans_le room)) left edges c.2).val
    let B := (((s.compile hn hc p left vec edges vr vd bits).networks u v room).val)
    bounded M Y = bounded M B.first ∧
    (s.right.Reg ⊕ Fin (s.table.wires s.fs.length).length) = B.right.Reg ∧
    s.decode.Reg = B.decode.Reg := by
  dsimp only
  unfold compile
  dsimp (config := {iota := false, proj := false}) only
  generalize PlainPacket.Computed.construct (K:=K) left (rate_pos p) s.upper p.positive.2.1 = packet
  obtain ⟨code,run⟩ := packet
  dsimp only
  generalize Addressed.first (u:=u) s.layout s.fs s.bands s.ports n code
    ((rate_pos p).trans_le s.upper) s.cap s.last (Nat.pos_of_mul_pos_left
      (((phi_bounds hn).1.trans_le p.many).trans_le room)) left edges run = U
  exact ⟨rfl,rfl,rfl⟩

def names (hn : 513 ≤ n) (hc : 2*(C+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d)
    (left vec : K → Prop)
    (edges : ∀ f ∈ s.fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, left e.2)
    (vr : Allowed vec s.right.gates) (vd : Allowed vec s.decode.gates)
    (bits : ∀ j, vec (s.table.scalar s.fs.length j))
    (up : 2 ≤ M) (slot : Labels M 1 s.S) (posJ : Nonempty s.J)
    (initial : Labels M 9 (GroupedRect.Combine.Inputs u v I x y)) (pack : 2304*t ≤ M)
    (sy : Labels M (7*t+3) s.right.Reg) (sz : Labels M (7*t+3) s.decode.Reg)
    (small : (s.table.wires s.fs.length).length ≤ M) (room : q ≤ u*v) :
    NamedRaw M t (((s.compile hn hc p left vec edges vr vd bits).networks u v room).val) := by
  have hq := (phi_bounds hn).1.trans_le p.many
  have pos := rate_pos p
  let c := PlainPacket.Computed.construct (K:=K) left pos s.upper p.positive.2.1
  have hv : 0 < v := Nat.pos_of_mul_pos_left (hq.trans_le room)
  have a := WireNames.first (u:=u) s.layout s.fs s.bands s.ports up slot posJ initial n c.1
    (pos.trans_le s.upper) s.cap s.last hv left edges c.2
    (WireNames.decoder up left pos s.upper p.positive.2.1 pack)
  have e := s.unpackPorts (M:=M) hn hc p left vec edges vr vd bits room
  exact ⟨e.1.mp a,(congrArg (Labels M (7*t+4)) e.2.1).mp
    ((sy.plus (Labels.ordinal small) up).extend (by omega)),
    (congrArg (Labels M (7*t+3)) e.2.2).mp sz⟩

end StoppedCode
end ThinMatmul.BudgetTransfer
