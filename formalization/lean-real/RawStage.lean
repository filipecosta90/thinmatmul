import RawLimits

/-! Install the generator on the first component of the actual compiled batch. -/
set_option cleanup.letToHave false
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer
open ShortListScale RealScores WindowPower WeightedScan StoppedList
open GroupedCopies GroupedRect.Combine Layer IntegralList ScanCircuit Transpose
open BoundedBank (Allowed)
open ThinMatmul.RawPort
universe u
variable {K : Type u} [Lean.Grind.CommRing K]
  {I x y k n q d t P r C D u v : ℕ}

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

variable {e : ℕ} {F : ListForm K (Target I x y k) r e}

variable {M : ℕ}

attribute [local instance] decideTuple

namespace StoppedCode
variable (s : StoppedCode K n q d t I x y k C)

private theorem rawFirstEq (hn : 513 ≤ n) (hc : 2*(C+1) ≤ n)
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
    FirstRun Y (firstLimit M) = FirstRun B.first (firstLimit M) := by
  dsimp only
  unfold compile
  dsimp (config := {iota := false, proj := false}) only
  generalize PlainPacket.Computed.construct (K:=K) left (rate_pos p) s.upper p.positive.2.1 = packet
  obtain ⟨code,run⟩ := packet
  dsimp only
  generalize Addressed.first (u:=u) s.layout s.fs s.bands s.ports n code
    ((rate_pos p).trans_le s.upper) s.cap s.last (Nat.pos_of_mul_pos_left
      (((phi_bounds hn).1.trans_le p.many).trans_le room)) left edges run = U
  rfl

def left (hn : 513 ≤ n) (hc : 2*(C+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d)
    (left vec : K → Prop)
    (edges : ∀ f ∈ s.fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, left e.2)
    (vr : Allowed vec s.right.gates) (vd : Allowed vec s.decode.gates)
    (bits : ∀ j, vec (s.table.scalar s.fs.length j))
    (base : BaseInputs s M) (arrays : u*v ≤ M) (room : q ≤ u*v) :
    FirstRun (((s.compile hn hc p left vec edges vr vd bits).networks u v room).val).first
      (firstLimit M) := by
  have hq := (phi_bounds hn).1.trans_le p.many
  have pos := rate_pos p
  let c := PlainPacket.Computed.construct (K:=K) left pos s.upper p.positive.2.1
  have hv : 0 < v := Nat.pos_of_mul_pos_left (hq.trans_le room)
  obtain ⟨le,sq,pr,_,_⟩ := common_le M
  let scan := fun j (f : s.S → ℚ) =>
    Repair.scan_bounds (Unpadded.prefixNet s.layout (s.fs.take j)) f (ratio n d)
      base.up (t:=t) base.orig base.slots
  let spec : BandSpec s.layout s.fs c.1 (common M) (u*v) c.2 :=
    ⟨coded left pos s.upper p.positive.2.1 base.up base.large,
     fun j => (base.prefix j).widen pr,arrays.trans le,base.length.trans le,
     (scan 0 (fun _ => 0)).1.trans le,fun f => (scan 0 f).2.1.trans le,
     fun j f i h => ((scan j f).2.2 i h).trans sq⟩
  let tab : TableSupply left s.layout s.fs s.bands n c.1 edges c.2 (u*v) (tableFee (common M)) :=
    RawPort.table s.layout s.fs n c.1 edges c.2 s.bands spec s.last (base.bands.trans le)
  have h : M ≤ firstRate M := Nat.le_add_left _ _
  have count : t ≤ M := by have := base.large; omega
  let a := RawPort.firstPlus (u:=u) s.layout s.fs s.bands s.ports n c.1
    (pos.trans_le s.upper) s.cap s.last hv left edges c.2 (firstRate M)
    (TableSupply.widen tab (by unfold firstRate;omega))
    (fun w => (base.key w).widen (by unfold firstRate; omega))
    (base.cache.trans h) (count.trans h) (arrays.trans h)
  exact (s.rawFirstEq (M:=M) hn hc p left vec edges vr vd bits room).mp a

end StoppedCode
end ThinMatmul.BudgetTransfer

