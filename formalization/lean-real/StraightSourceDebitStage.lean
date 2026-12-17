import StraightSourceDebitFirst
import StraightSourceDebitVector
import StraightStopped

set_option autoImplicit false
set_option maxHeartbeats 135000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer
open ShortListScale RealScores WindowPower WeightedScan StoppedList
open GroupedCopies GroupedRect.Combine Layer IntegralList ScanCircuit Transpose
open BoundedBank (Allowed)
open ThinMatmul.SourceDebit
universe u
variable {K : Type u} [Lean.Grind.CommRing K]
  {I x y k n q d t P r C D u v : ℕ}

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

variable {e : ℕ} {F : ListForm K (Target I x y k) r e}

def SparseSource (B : Batch F u v) : Prop :=
  compact B.first ∧ compact B.right ∧ compact B.decode

attribute [local instance] decideTuple

namespace StoppedCode
variable (s : StoppedCode K n q d t I x y k C)

theorem sparse_source (hn : 513 ≤ n) (hc : 2*(C+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d)
    (left vec : K → Prop)
    (edges : ∀ f ∈ s.fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, left e.2)
    (vr : Allowed vec s.right.gates) (vd : Allowed vec s.decode.gates)
    (bits : ∀ j, vec (s.table.scalar s.fs.length j))
    (sy : compact s.right) (sz : compact s.decode) (room : q ≤ u*v) :
    SparseSource (((s.compile hn hc p left vec edges vr vd bits).networks u v room).val) := by
  have hq := (phi_bounds hn).1.trans_le p.many
  have pos := rate_pos p
  let c := PlainPacket.Computed.construct (K:=K) left pos s.upper p.positive.2.1
  have hv : 0 < v := Nat.pos_of_mul_pos_left (hq.trans_le room)
  have a := SourceDebit.first (u:=u) s.layout s.fs s.bands s.ports n c.1
    (pos.trans_le s.upper) s.cap s.last hv left edges c.2
    (SourceDebit.decoder left pos s.upper p.positive.2.1)
  unfold compile
  dsimp (config := {iota := false, proj := false}) only [c] at a ⊢
  generalize PlainPacket.Computed.construct (K:=K) left pos s.upper p.positive.2.1 = packet at a ⊢
  obtain ⟨code,run⟩ := packet
  dsimp only at a ⊢
  generalize Addressed.first (u:=u) s.layout s.fs s.bands s.ports n code
    (pos.trans_le s.upper) s.cap s.last hv left edges run = M at a ⊢
  exact ⟨a,SourceDebit.right sy (s.table.origin s.fs.length) (s.table.scalar s.fs.length),
    SourceDebit.decode sz (s.table.origin s.fs.length)⟩

end StoppedCode
end ThinMatmul.BudgetTransfer
