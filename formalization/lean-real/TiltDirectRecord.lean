import TiltDirectMeter

/-! The actual three operand tapes and the corresponding algebra
instructions. The two calculations use precisely the same source. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat
open RawPort ShortListScale IntegralPlain IntegralAlgebra IntegralList
open GroupedCopies GroupedRect.Combine
variable {I x y k m n q t d C M u v P D N r e : ℕ}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

structure Rendered (t P : ℕ)
    {F : ListForm (E m) (Target I x y k) r e} (G : Batch F u v) where
  run : OperandRun G (Data.firstBill P t u v + 200) (preFee P t)
  labels : NamedRaw P t G

namespace Rendered
variable {F : ListForm (E m) (Target I x y k) r e} {G : Batch F u v}
  (s : Rendered t P G)

def writes := s.run.tapes s.labels

theorem exact : s.writes =
    ((WireNames.write G.first s.labels.left).map RawPort.pack,
     (WireNames.write G.right s.labels.right).map RawPort.pack,
     (WireNames.write G.decode s.labels.out).map RawPort.pack) :=
  s.run.exact _

def bill (n : ℕ) :=
  s.run.steps + s.run.traffic s.labels + s.labels.cost + streamSize G + Scales.stream n G

theorem bill_le (hi : I ≤ P) (hx : x ≤ P) (hy : y ≤ P) (hk : k ≤ P)
    (hu : u ≤ P) (hv : v ≤ P) (hr : r ≤ P) (he : e ≤ P)
    (ht : 2304*t ≤ P) (raw : streamSize G ≤ P)
    (b : P ≤ directBase C D N)
    (scales : Scales.stream n G ≤ streamSize G * scaleLimit C N) :
    s.bill n ≤ directCap C D N := by
  have step := portCost_le s.run.left s.run.right s.run.out s.run.ls s.run.rs s.run.os
    hi hx hy hk hu hv hr he raw
  have bound : s.run.steps ≤ Data.streamLimit (directBase C D N) :=
    step.trans (Data.stream_le b (by omega) (hu.trans b) (hv.trans b))
  have probes := (s.run.traffic_le s.labels ht raw).trans (Nat.mul_le_mul bound (probe_mono b))
  have written := s.labels.cost_le hi hx hy hk hu hv hr he ht raw
  have names : costLimit P ≤ costLimit (directBase C D N) := by unfold costLimit;gcongr
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add bound probes)
    (written.trans names)) (raw.trans b)) (scales.trans (Nat.mul_le_mul_right _ (raw.trans b)))

end Rendered

namespace Data
variable (a : Data I x y k m)
  (hn : 513 ≤ n) (hm : M^2 ≤ n) (pos : 1 ≤ M)
  (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k) (h : a.WideValid n d C M)
  (room : q ≤ u*v) (copies : 7 ≤ I)

def render_direct (sane : ReadyDirect a u v t P) :
    Rendered t P (((a.wideSourceCode hn hm pos p s h).2 u v room).1) :=
  ⟨a.wide_operands hn hm pos p s h room (by have := sane.time;omega)
      sane.ii sane.xx sane.yy sane.kk sane.rank sane.right sane.decode sane.slots,
    a.wide_names hn hm pos p s h room sane.copies sane.up sane.ii sane.xx sane.yy sane.kk
      sane.rank sane.right sane.decode sane.slots sane.uu sane.vv⟩

def direct_fee :=
  let size := streamSize (((a.wideSourceCode hn hm pos p s h).2 u v room).1)
  let sane := (a.extent_ready u v t size copies).1
  (a.render_direct hn hm pos p s h room sane).bill n

theorem direct_fee_le (bound : m ≤ dim n) (fit : 2^(n*q) ≤ N) (hu : u ≤ N) (hv : v ≤ N)
    (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D)
    (loaded : Writing.Ready a (viewBase C D N)) :
    a.direct_fee hn hm pos p s h room copies ≤ directCap C D N := by
  let size := streamSize (((a.wideSourceCode hn hm pos p s h).2 u v room).1)
  obtain ⟨sane,raw⟩ := a.extent_ready u v t size copies
  obtain ⟨fits,sz⟩ := a.direct_guard hn hm pos p s h room copies fit hu hv sizes loaded
  have cap : a.extent u v t size ≤ directBase C D N := a.extent_le fits sz
  have charge := a.direct_scales hn hm pos p s h room bound (guarded_power p fit).1
  exact (a.render_direct hn hm pos p s h room sane).bill_le sane.ii sane.xx sane.yy sane.kk
    sane.uu sane.vv sane.rank sane.slots sane.time raw cap charge

end Data
end ThinMatmul.BudgetTransfer.Flat
