import PlaceWireClock

/-! Exact recovery of a history, a carried row and two returned dots
from one incoming row number. All three radices are recomputed by
bounded traversals. The axis tuple is shared with the input. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5800
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open LiveCap.Computed.Unrank
open PackedHistory (Batch History all)
open PackedRestriction (Row box Dot returning)
open MultiState (Coord schedule)
open SingleRun (radix)
open ThinMatmul.ChainRows.Prefix.HistoryCost.Mask (inputWidth)
open Population (ell)
variable {S N X d n I U V s : ℕ} {l : List Batch} {a : Fin 3}

abbrev Terminal (n : ℕ) (l : List Batch) (a : Fin 3) (I U V s : ℕ) :=
  Coord (I*(all l).length)
    (U*(box (SingleRun.right n l (a+2)) (arity n l)).length)
    (V*(box (SingleRun.right n l (a+1)) (arity n l)).length) s

def unpack (n : ℕ) (l : List Batch) (a : Fin 3) (z : Terminal n l a I U V s) :=
  PackedBranch.unpack l (box (SingleRun.right n l (a+2)) (arity n l))
    (box (SingleRun.right n l (a+1)) (arity n l)) z

theorem returned (z : Terminal n l a I U V s) :
    (unpack n l a z).2.2 ∈ returning (arity n l) (SingleRun.right n l) a :=
  MultiTensor.mem_pair (PackedBranch.choose_mem ..) (PackedBranch.choose_mem ..)

theorem reduced (f : Fin s → ℕ) (z : Terminal n l a I U V s)
    (hz : z ∈ schedule _ _ _ f) : (unpack n l a z).2.1 ∈ schedule I U V f :=
  MultiState.scheduled.mpr ((MultiState.scheduled (x:=z)).mp hz)

theorem hist_pair (x : Fin (I*(all l).length)) :
    (histories l x.val).value =
      ((PackedBranch.choose (all l) x).1.val,(PackedBranch.choose (all l) x).2) :=
  decoded x (histories l) (histories_at l)

theorem box_pair (n : ℕ) (x : History l) (a : Fin 3) (d : ℕ)
    (y : Fin (U*(box (SingleRun.right n l a) d).length)) :
    (boxes (dimension n x a) d y.val).value =
      ((PackedBranch.choose _ y).1.val,(PackedBranch.choose _ y).2) := by
  rw [boxes_eq _ _ (dimension_eq n x a)]
  exact decoded y (boxRead _ _) (box_at _ _)

def lookup (n : ℕ) (l : List Batch) (a : Fin 3) (z : Terminal n l a I U V s) :
    Invoice (History l × Coord I U V s × Dot) :=
  let clock := span (radix n) l
  let h := histories l z.1.val
  let b := boxes (dimension n h.value.2 (a+2)) clock.value z.2.1.val
  let c := boxes (dimension n h.value.2 (a+1)) clock.value z.2.2.1.val
  let i : Fin I := ⟨h.value.1,by
    unfold h;rw [hist_pair];exact (PackedBranch.choose _ z.1).1.isLt⟩
  let j : Fin U := ⟨b.value.1,by
    unfold b clock;rw [span_eq,box_pair];exact (PackedBranch.choose _ z.2.1).1.isLt⟩
  let k : Fin V := ⟨c.value.1,by
    unfold c clock;rw [span_eq,box_pair];exact (PackedBranch.choose _ z.2.2.1).1.isLt⟩
  ⟨(h.value.2,(i,j,k,z.2.2.2),b.value.2,c.value.2),h.bits+b.bits+c.bits+clock.bits+24⟩

theorem lookup_eq (z : Terminal n l a I U V s) :
    (lookup n l a z).value = unpack n l a z := by
  simp only [lookup,unpack,PackedBranch.unpack,hist_pair,span_eq,arity,box_pair]

def lookupFee (n N S X : ℕ) :=
  let r := dotFee (inputWidth n N) N S X
  X+4 + N * nextFee S X + r+r+clockFee (inputWidth n N) N S+24

def Small (X : ℕ) (z : Coord I U V s) : Prop :=
  z.1.val.log2 ≤ X ∧ z.2.1.val.log2 ≤ X ∧ z.2.2.1.val.log2 ≤ X ∧
    ∀ i, (z.2.2.2 i).log2 ≤ X

theorem lookup_fee (z : Terminal n l a I U V s) (hl : l.length ≤ N)
    (hs : mass l ≤ S) (e : Small X z) :
    (lookup n l a z).bits ≤ lookupFee n N S X := by
  have dd : arity n l ≤ S := (columns_le _ _).trans hs
  have h := (histories_le l hs e.1).2
  let x := (histories l z.1.val).value.2
  have left := boxes_cost n x (a+2) hl hs dd e.2.1
  have right := boxes_cost n x (a+1) hl hs dd e.2.2.1
  simp only [lookup,span_eq]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)) left) right)
    (span_cost n l hl hs)) _

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
