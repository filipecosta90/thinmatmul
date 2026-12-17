import RamProbeView

/-! Instrument the complete linking expression for a grouped frame.
Input templates, the three component listings and the narrow panel
serve as the leaves. Each leaf is an already stored table of outputs. -/
namespace ThinMatmul.WordRAM.Flat
open Straight Panel
open FiniteFormula (grid)
variable {I x y k r e u v a b c N M d t : ℕ}

namespace Probe

def project {W : Type} (P : Straight.Add (Grid a b) W) (x y : ℕ) :
    Probe (Tray.project P x y) 3 :=
  ((leaf P).par (grid x y)).route _ _

end Probe

namespace Frame
variable (L : Frame I x y k r e u v) (P : MM a b c) (T : Tray P.W I d) (hx : 0<x) (hk : 0<k)

def leftView : Probe (L.left P T) 8 := by
  unfold left
  exact (((Probe.project P.x x y).par (grid u v)).tap
    (((Probe.leaf L.first.lower).par (Schedule.fin d)).route _ _)).route _ _

def nextView : Probe (L.next P T) 6 := by
  unfold next
  exact (Probe.project P.y y k).seq
    (((Probe.leaf L.right.lower).par (Schedule.fin d)).route _ _)

def outView : Probe (L.out P T hx hk) 5 := by
  unfold out Tray.outgoing
  exact ((Probe.leaf L.decode.lower).par (Schedule.fin d)).seq
    (((Probe.leaf P.z).par (grid x k)).route _ _)

end Frame

def assembled {A Q : Type} [DecidableEq A] [DecidableEq Q]
    (F : Batched a b c A Q)
    {X : Straight.Add (Grid u v × Grid a b) (Grid u v × A)}
    {Y : Straight.Add (Grid b c) Q} {Z : Straight.Add Q (Grid a c)}
    (left : Probe X 8) (right : Probe Y 6) (out : Probe Z 5)
    (hu : 0<u) (ht : 0<t) (C : MM u v t)
    (rows : N≤a*u) (inner : M≤b*v) :
    View ((F.build X Y Z hu ht C).cropCode rows inner (Nat.le_refl _)) 13 := by
  let stages := Schedule.fin (F.tasks t).length
  constructor
  · exact (Probe.leaf _).seq ((left.route _ _).seq
      (((Probe.leaf C.x).par stages).route _ _))
  · refine Probe.relax (m:=12) ?_ (by decide)
    exact (Probe.leaf _).seq (((right.par (Schedule.fin v)).route _ _).seq
      ((Probe.leaf (F.dispatch v t)).seq ((Probe.leaf C.y).par stages)))
  · refine Probe.relax (m:=10) ?_ (by decide)
    exact (((Probe.leaf C.z).par stages).seq
      ((out.par (Schedule.fin u)).route _ _)).route _ _

namespace Frame
set_option exponentiation.threshold 262144
variable (L : Frame I x y k r e u v) (P : MM a b c) [DecidableEq P.W]
    (hp : 0 < P.products) (hi : 0<I) (hx : 0<x) (hk : 0<k) (hu : 0<u) (hv : 0<v)
    (rows : N≤a*x*u) (inner : M≤b*y*v)

def view : View (L.compile P hx hk hp hi hu hv rows inner) 13 :=
  let T := arrange P hp hi
  let w := span_spec hu hv
  let C := panelCode w.2.1 w.2.2.1 w.1
  assembled (L.plan P T hx hk hu hv) (L.leftView P T) (L.nextView P T)
    (L.outView P T hx hk) hu w.1 C rows inner

end Frame
end ThinMatmul.WordRAM.Flat
