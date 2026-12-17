import ThinMatmul.MultiPairs

/-! The three positions of the held leg, including the mirrored batch.
All choices use the same field points cropped to the necessary length. -/
namespace ThinMatmul.MultiState
open ThinMatmul.Population
universe u
variable {K : Type u} {n k L : Nat} {J : Job} {x y z : Nat}

def Available (K : Type u) (n k : Nat) : Prop :=
  ∃ q : Fin (2^n + 2^(n+k) - 1) → K, Function.Injective q

theorem Available.points (h : Available K n k) (b : Bool) :
    ∃ q : Fin (2^n + outputLength n k b - 1) → K, Function.Injective q := by
  obtain ⟨q,hq⟩ := h
  have le : outputLength n k b ≤ 2^(n+k) := by
    unfold outputLength
    apply Nat.pow_le_pow_right (by decide)
    split <;> omega
  let e := show 2^n + outputLength n k b - 1 ≤ 2^n + 2^(n+k) - 1 by omega
  exact ⟨q ∘ Fin.castLE e,fun _ _ h => Fin.ext (congrArg (@Fin.val (2^n + 2^(n+k) - 1)) (hq h))⟩

structure Ready (L n : Nat) (J : Job) (x y z : Nat) : Prop where
  valid : J.move.Valid
  length : J.size ≤ L
  bound : J.move.before ≤ 2^n
  size : mult J.move J.early * J.move.h = y+1+(z+1)+x

namespace Ready
variable (h : Ready L n J x y z) (pts : Available K n k)
include h pts

theorem one (I U V W : Nat) :
    Carries K L n k 1 ⟨I,U,V,W⟩ ⟨J.copies n k I,U,J.dots n k V,W⟩
      (before J x y) (after J x y z) := by
  obtain ⟨q,hq⟩ := pts.points J.reads
  rw [← parent_eq,← child_eq _ _ _ _ h.valid]
  exact Carries.job J _ _ _ _ h.valid h.size (Nat.succ_pos _) (Nat.succ_pos _) h.length h.bound q hq

theorem width (d : Dots) (reads : J.reads = false) :
    Paired K L n k 2 d (d.doPair J n k) (before J x y) (after J x y z) := by
  unfold Dots.doPair
  rw [reads]
  exact Paired.pair (i := 1) (j := 1) (f := ⟨J.copies n k d.copies,d.side,J.dots n k d.width⟩)
    (one h pts _ _ _ _) (one h pts _ _ _ _)

theorem first (d : Dots) (reads : J.reads = true) :
    Paired K L n k 2 d (d.doPair J n k) ((before J x y).map Shape.turn) ((after J x y z).map Shape.turn) := by
  have p := (h.one pts d.copies d.side d.side d.width).turn
  have q := (h.one pts (J.copies n k d.copies) (J.dots n k d.side) d.side d.width).turn.reflect
  unfold Dots.doPair
  rw [reads]
  exact (p.more _).trans ((q.more _).reorder List.perm_append_comm List.perm_append_comm)

theorem second (d : Dots) (reads : J.reads = true) :
    Paired K L n k 2 d (d.doPair J n k) (((before J x y).map Shape.turn).map Shape.turn)
      (((after J x y z).map Shape.turn).map Shape.turn) := by
  have p := (h.one pts d.copies d.width d.side d.side).turn.turn
  have q := (h.one pts (J.copies n k d.copies) d.width d.side (J.dots n k d.side)).turn.turn.reflect
  unfold Dots.doPair
  rw [reads]
  exact (p.more _).trans ((q.more _).reorder List.perm_append_comm List.perm_append_comm)

end Ready
end ThinMatmul.MultiState
