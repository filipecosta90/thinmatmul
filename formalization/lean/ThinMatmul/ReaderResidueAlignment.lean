import ThinMatmul.ReaderResidueOrdinary
import ThinMatmul.ReaderResidueSlots

/-!
# Reindexing the reader diagonal on the two shared indices

Fix the parent digit. Its shared index v supplies the copy coordinate
and the repetition, while w is passive. The fine residue and local
degree are recovered by Euclidean division by h. These explicit
bijections transfer the two diagonal matrices to the slots of a part.
-/

namespace ThinMatmul.ReaderResidue
open Lean.Grind ThinMatmul.ReaderSwap
open ThinMatmul.Copies (combine major minor)
universe u
variable {d h n v w a N : Nat} {s : Bool}

def monomial (hd : 0 < d) (hh : 0 < h) (div : d ∣ h) (t : Fin d) (u : Nat) :
    Iso {i : Fin (u*h) // label hd i.val = t} (Fine hd h t × Fin u) where
  run x := (⟨label hh x.val.val,(label_reduce hd hh div _).trans x.property⟩,
    ⟨x.val.val/h,(Nat.div_lt_iff_lt_mul hh).mpr x.val.isLt⟩)
  undo z := ⟨⟨pos z.1.val z.2.val,(pos_lt _ _ _).mpr z.2.isLt⟩,
    (pos_label hd div _ _).trans z.1.property⟩
  left x := Subtype.ext (Fin.ext (label_pos hh x.val.val))
  right z := by
    refine Prod.ext (Subtype.ext ?_) (Fin.ext ?_)
    · exact (pos_label hh (Nat.dvd_refl h) _ _).trans
        (Fin.ext (Nat.mod_eq_of_lt z.1.val.isLt))
    · simp [pos,Nat.add_mul_div_left _ _ hh,Nat.div_eq_of_lt z.1.val.isLt]

def splitIndex (ha : 0 < a) (dv : a ∣ v) : Iso (Fin v) (Fin (v/a) × Fin a) where
  run i := (block ha dv i,digit ha dv i)
  undo z := join dv z.1 z.2
  left := join_block_digit ha dv
  right z := by simp

/-- The swap leaves the high part of the shared index fixed. The low
    part supplies the copy coordinate, and the fixed parent digit goes
    into the repetition. -/
theorem split_swap (ha : 0 < a) (dv : a ∣ v) (x : Fin a) (i : Fin v) :
    let z := (splitIndex ha dv).run i
    swap ha dv (x,i) = (z.2,join dv z.1 x) := rfl

abbrev Arranged (hd : 0 < d) (t : Fin d) (h n v w a : Nat) :=
  (Fin w × Fin (v/a)) × (Fine hd h t × Fin (n+1)) × Fin a

def arrange (hd : 0 < d) (hh : 0 < h) (div : d ∣ h) (t : Fin d)
    (n w : Nat) (ha : 0 < a) (dv : a ∣ v) :
    Iso (Slot hd t v w ((n+1)*h)) (Arranged hd t h n v w a) :=
  let u := monomial hd hh div t (n+1)
  let b := splitIndex ha dv
  { run := fun x => ((x.2.1,(b.run x.1).1),u.run x.2.2,(b.run x.1).2)
    undo := fun z => (b.undo (z.1.2,z.2.2),z.1.1,u.undo z.2.1)
    left := by intro x; simp [b.left,u.left]
    right := by intro z; simp [b.right,u.right] }

def toOrdinary (s : Bool) (hn : 0 < n) (hd : 0 < d) (t : Fin d) (h v w : Nat) :
    Iso (Arranged hd t h n v w (a0 s n))
      ((Fin w × Fin (v/a0 s n)) × OrdGrid s n hd h t) where
  run z := (z.1,z.2.1.1,z.2.1.2,major hn z.2.2,minor hn z.2.2)
  undo x := (x.1,(x.2.1,x.2.2.1),combine x.2.2.2.1 x.2.2.2.2)
  left z := Prod.ext rfl (Prod.ext rfl (Copies.join_split hn z.2.2))
  right x := by simp

def toExchange (s : Bool) (n : Nat) (hd : 0 < d) (div : d ∣ h) (t : Fin d) (v w : Nat) :
    Iso (Arranged hd t h n v w (a1 s n))
      ((Fin w × Fin (v/a1 s n)) × ExGrid s n hd h t.rev) where
  run z := (z.1,reverseIndex hd div t z.2.1.1,z.2.1.2,z.2.2)
  undo x := (x.1,(restoreIndex hd div t x.2.1,x.2.2.1),x.2.2.2)
  left _ := Prod.ext rfl (Prod.ext (Prod.ext (Subtype.ext (Fin.rev_rev _)) rfl) rfl)
  right _ := Prod.ext rfl (Prod.ext (Subtype.ext (Fin.rev_rev _)) rfl)

def ordinarySlots (K : Type u) [CommRing K] (s : Bool) (hn : 0 < n)
    (hd : 0 < d) (hh : 0 < h) (div : d ∣ h) (t : Fin d) (w : Nat) (dv : a0 s n ∣ v) :
    SpareCopies.Iso K (Slot hd t v w ((n+1)*h)) :=
  let a := arrange hd hh div t n w (Nat.mul_pos (Nat.succ_pos _) hn) dv
  let e := a.thenDo (toOrdinary s hn hd t h v w)
  reindex e.inverse (copies _ (ordinaryMatrix K s hn hd h t))

def exchangeSlots (K : Type u) [CommRing K] (s : Bool) (hn : 0 < n)
    (hd : 0 < d) (hh : 0 < h) (div : d ∣ h) (t : Fin d) (w : Nat) (dv : a1 s n ∣ v) :
    SpareCopies.Iso K (Slot hd t v w ((n+1)*h)) :=
  let a := arrange hd hh div t n w (width_pos (second := s) (branch := true) hn) dv
  let e := a.thenDo (toExchange s n hd div t v w)
  reindex e.inverse (copies _ (exchangeMatrix K s hn hd div t.rev))

/-- A linear, invertible diagonal on the actual window part. v is the
    rounded active index and w the other index. -/
def onShape (K : Type u) [CommRing K] (s branch : Bool) (hn : 0 < n)
    (hh : 0 < h) (p : Shape N) (div : p.d ∣ h) (len : p.L = (n+1)*h)
    (dv : width s branch n ∣ p.v) : SpareCopies.Iso K p.Point := by
  change SpareCopies.Iso K (Slot p.positive p.t p.v p.w p.L)
  rw [len]
  cases branch with
  | false => exact ordinarySlots K s hn _ hh div p.t p.w dv
  | true => exact exchangeSlots K s hn _ hh div p.t p.w dv

end ThinMatmul.ReaderResidue
