import VectorKeys

/-! Reader interfaces for the actual Key, Slot, and Entry of a
powered table. Complete table scans are allowed for individual
ordinal lookups. No word search is used in a base change. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 350000
namespace ThinMatmul.BudgetTransfer.Flat.Data
open RawPort WindowPower StoppedList
open RawPort.Vector (Guard wordKeys ordSlots triple atLetters)
open ShortListScale
variable {I x y k n d t C m q M : ℕ} (a : Data I x y k m)

def keyRead (small : a.s ≤ M) (i : Fin a.j) : Read (a.key i) ((M+1)*16) :=
  ⟨(a.keys.read i,(i.val+1)*16),rfl,
    Nat.mul_le_mul_right _ (Nat.succ_le_succ (i.isLt.le.trans (a.orig_le_slots.trans small)))⟩

def readFromSlot (small : a.s ≤ M) (i : Fin a.s) : Read (a.layout.atSlot i) ((M+1)*16) :=
  ⟨(a.fromSlot.read i,(i.val+1)*16),rfl,
    Nat.mul_le_mul_right _ (Nat.succ_le_succ (i.isLt.le.trans small))⟩

def slotRead (small : a.r ≤ M) (i : Fin a.r) : Read (a.slotCode i) ((M+1)*16) :=
  ⟨((a.target.read i).1,(i.val+1)*16),rfl,
    Nat.mul_le_mul_right _ (Nat.succ_le_succ (i.isLt.le.trans small))⟩

def sourceRead (ct : t ≤ M) (hs : a.s ≤ M) (w : Tuple (Fin a.s) t) :
    Read (StoppedList.source a.layout t w) (wiringFee M) :=
  let c := atLetters (M:=M) a.layout
    ⟨fun i => (a.readFromSlot hs i).out,fun i => (a.readFromSlot hs i).hit,fun i => (a.readFromSlot hs i).fee⟩ t
  ⟨c.run w,c.ok w,(c.fee w).trans (word_bound ct)⟩

def wiringKey (p : WideList.Parameters n (Φ n) q t d) (_h : a.Valid n d C)
    (s : Fits I x y k) (ct : t ≤ M) (hi : I^t ≤ M) (xx : x^t ≤ M) (yy : y^t ≤ M)
    (_hr : a.r^t ≤ M) (hs : a.s ≤ M) (dummy : Input (I^t) (x^t) (y^t))
    (w : List (Fin a.j)) : Read ((a.wiringCode t dummy).key w) (wiringFee M) :=
  let tp := p.positive.2.1.ne'
  let xp := s.nonempty.trans_le (le_min_iff.mp s.fits).1
  let yp := s.nonempty.trans_le (le_min_iff.mp s.fits).2
  let gi : Guard M t I := ⟨s.copies,ct,hi,(Nat.le_self_pow tp _).trans hi⟩
  let gx : Guard M t x := ⟨xp,ct,xx,(Nat.le_self_pow tp _).trans xx⟩
  let gy : Guard M t y := ⟨yp,ct,yy,(Nat.le_self_pow tp _).trans yy⟩
  let c := wordKeys a.key
    ⟨fun i => (a.keyRead hs i).out,fun i => (a.keyRead hs i).hit,fun i => (a.keyRead hs i).fee⟩
    (triple gi gx gy) t le_rfl
  ⟨c.run w,c.ok w,(c.fee w).trans (word_bound ct)⟩

def wiringSlot (p : WideList.Parameters n (Φ n) q t d) (h : a.Valid n d C)
    (s : Fits I x y k) (ct : t ≤ M) (_hi : I^t ≤ M) (_xx : x^t ≤ M) (_yy : y^t ≤ M)
    (hr : a.r^t ≤ M) (_hs : a.s ≤ M) (dummy : Input (I^t) (x^t) (y^t))
    (w : Fin (a.r^t)) : Read ((a.wiringCode t dummy).slot w) (wiringFee M) :=
  let r := (Nat.le_self_pow p.positive.2.1.ne' _).trans hr
  let g : Guard M t a.r := ⟨(a.positive h s).1,ct,hr,r⟩
  let c := ordSlots a.slotCode
    ⟨fun i => (a.slotRead r i).out,fun i => (a.slotRead r i).hit,fun i => (a.slotRead r i).fee⟩
    (RawPort.Vector.single g) t le_rfl
  ⟨c.run w,c.ok w,(c.fee w).trans (word_bound ct)⟩

def wiringEntry (p : WideList.Parameters n (Φ n) q t d) (h : a.Valid n d C)
    (s : Fits I x y k) (ct : t ≤ M) (hi : I^t ≤ M) (xx : x^t ≤ M) (yy : y^t ≤ M)
    (hr : a.r^t ≤ M) (hs : a.s ≤ M) (dummy : Input (I^t) (x^t) (y^t))
    (w : Tuple (Fin a.s) t) :
    Read ((StoppedList.source a.layout t w).bind (a.wiringCode t dummy).key)
      (wiringFee M+wiringFee M+8) :=
  let y := a.sourceRead ct hs w
  let z := a.wiringKey p h s ct hi xx yy hr hs dummy
  { out := match y.out.1 with
      | none => (none,y.out.2+8)
      | some js => let x := z js; (x.out.1,y.out.2+x.out.2+8)
    hit := by
      refine Eq.trans ?_ (congrArg (fun r => Option.bind r (a.wiringCode t dummy).key) y.hit)
      cases y.out.1 with
      | none => rfl
      | some js => exact (z js).hit
    fee := by
      have u := y.fee
      cases y.out.1 with
      | none => dsimp only;omega
      | some js => exact Nat.add_le_add_right (Nat.add_le_add u (z js).fee) _ }

end ThinMatmul.BudgetTransfer.Flat.Data
