import ThinMatmul.PackedFourier
import ThinMatmul.SingleRunGroup
import ThinMatmul.SingleRunOrders

/-! Use a common reservation for the auxiliary rank, independently
of the actual orders chosen for the transforms. -/
namespace ThinMatmul.PackedFourier
open Lean.Grind MultiTensor PackedRestriction
open PackedHistory (Batch)
open PackedReserve (Within discard discarded)
open PackedBranch (Group Dots Shapes Job config batches times finalDots volume)
open SingleRun (radix columns out right admissible issued)
universe u
variable {K : Type u} [CommRing K] {B d n s H : Nat} {l : List Batch}
  {A L P R : Dimensions} {bs : List (List Job)} {V : Dots} {F G : Shapes s}

noncomputable section

def gridOn (A L : Dimensions) (q : Table K P d)
    (room : Within d (plus A L) P) (cap : Within d P R) :
    Rank (grid K d A L) where
  Wire := Wire R d
  eq := inferInstance
  wires := wires R d
  distinct := wires_nd R d
  formula := (discard K cap).thenDo (q.gridRank A L room).formula

theorem unused (A L : Dimensions) (q : Table K P d)
    (room : Within d (plus A L) P) (cap : Within d P R) (z : Wire R d)
    (outside : ∀ x, PackedReserve.embed cap x ≠ z) :
    let f := (gridOn A L q room cap).formula.maps
    (∀ x, f.left x z = 0) ∧ (∀ y, f.right y z = 0) ∧ (∀ t, f.out t z = 0) :=
  discarded cap (q.gridRank A L room).formula z outside

def auxOn (B : Nat) (l : List Batch) (L : Dimensions) (q : Table K P d)
    (room : Within d (plus (sizes B l) L) P) (cap : Within d P R) :
    Rank (auxiliary K B d l L) :=
  (Rank.direct (tags B l) (tags_nd B l)).prod (gridOn (sizes B l) L q room cap)

theorem scheduled (B : Nat) (l : List Batch) (L : Dimensions) (q : Table K P d)
    (room : Within d (plus (sizes B l) L) P) (cap : Within d P R) :
    (auxOn B l L q room cap).terms = budget B d l R := by
  rw (config := {transparency := .default}) [auxOn,Rank.terms_prod]
  change (tags B l).length * (wires R d).length = _
  rw [tags_length,wire_count]
  rfl

structure Orders (K : Type u) [CommRing K] (n : Nat) (l : List Batch) where
  P : Dimensions
  q : Table K P (columns (radix n) l)
  room : Within (columns (radix n) l) (out n l) P
  cap : Within (columns (radix n) l) P (PackedReserve.reserve n (out n l))

def played (g : Group s H bs V F G) (I : Nat) (pos : 0 < H)
    (small : admissible n (batches bs)) (o : Orders K n (batches bs))
    (reader : Group.Reader K := Group.direct K) :
    Restriction ((config I V F).tensor K)
      ((config (issued n I (batches bs))
        (times (finalDots H bs V) (volume (columns (radix n) (batches bs))
          (right n (batches bs)))) G).tensor K) := by
  have f := g.byRank I pos (SingleRun.radix_size n).1
    (SingleRun.columns_spec.mpr (Nat.le_refl _)) small
    (auxOn (radix n) (batches bs) (right n (batches bs)) o.q o.room o.cap) reader
  rw (config := {transparency := .default}) [scheduled (radix n) (batches bs)
    (right n (batches bs)) o.q o.room o.cap,PackedHistory.all_length,Nat.mul_comm (I / _)] at f
  exact f

end
end ThinMatmul.PackedFourier
