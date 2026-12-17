import MeshReplayData

/-! A page at one prime includes the modulus and the total clearing
exponent. The exponent is the one in the Bézout pass. Replaying a
valid page returns the actual source, including gates and numbering. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Trace.Replay
open Scale IntegralAlgebra IntegralPlain ShortListScale SmoothOrders
variable {n d C A I x y k r P b v p : ℕ} {z : Size}

structure Page (r : ℕ) where
  modulus : ℕ
  rows : Table r modulus
  exponent : ℕ

def Page.read (t : Page r) (I x y k P : ℕ) (hr : 0<r) :=
  replay I x y k P hr t.rows t.exponent

def Page.issued (t : Page r) (hr : 0<r)
    (h : (t.read I x y k P hr).Legal v b p) : PackedSource t.modulus I x y k r v b p :=
  (t.read I x y k P hr).supply h

variable (u : Itinerary z C A n d) (hn : 513≤n) (hd : Φ n≤d)
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

def write (i : choices n) : Page (resources C n d) :=
  ⟨Engine.moduli n (Loan.trace u.ts) i,plate u hn hd i,
   JointTable.degree u hn (Engine.scripts u hn hd) i⟩

def readPage (i : choices n) :=
  (write u hn hd i).read u.num (u.width .y) (u.width .z) (u.width .x)
    (BodyColumns.width d) (JointTable.resource_pos C n d)

def direct (i : choices n) :
    Data (Engine.moduli n (Loan.trace u.ts) i) u.num (u.width .y) (u.width .z)
      (u.width .x) (resources C n d) :=
  let L := (Engine.scripts u hn hd i).supplied
  ⟨L.1.exponent,L.1.list,L.2.val.first,L.2.val.right,L.2.val.decode⟩

theorem readPage_eq (i : choices n) : readPage u hn hd i = direct u hn hd i := by
  let a := Engine.scripts u hn hd i
  let v : Connections u.num (u.width .y) (u.width .z) (u.width .x) (resources C n d) :=
    ⟨a.lx,a.ly,a.lz,a.ports⟩
  exact unpack (JointTable.resource_pos C n d) v a.ax a.ay a.az (JointTable.readDegree a)

theorem legal (i : choices n) :
    (readPage u hn hd i).Legal (resources C n d * expense d^5) (n^29) (expense d) := by
  rw [readPage_eq]
  let a := (Engine.scripts u hn hd i).supplied
  exact ⟨a.1.power,a.1.multiple,a.2.val.first_ok,a.2.val.right_ok,a.2.val.decode_ok,
    a.2.property.1,a.2.property.2⟩

theorem supply_eq (i : choices n) :
    (readPage u hn hd i).supply (legal u hn hd i) =
      (Engine.scripts u hn hd i).supplied := by
  generalize h : legal u hn hd i = e
  clear h
  revert e
  rw [readPage_eq]
  exact fun _ => rfl

end ThinMatmul.Aspect.Mesh.Trace.Replay
