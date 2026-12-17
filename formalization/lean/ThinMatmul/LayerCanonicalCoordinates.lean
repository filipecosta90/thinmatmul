import ThinMatmul.LayerReader
import ThinMatmul.BatchCanonicalRestriction

/-!
# Canonical coordinate changes of a batch are injective

Incomplete groups and unused coordinates go to zero. These changes
can be folded into the adjacent passes as partial coordinate reads.
-/
namespace ThinMatmul.Layer.Canonical
open Lean.Grind ThinMatmul.BatchCanonical ThinMatmul.BatchRestriction
open ThinMatmul.Interpolate ThinMatmul.MultiTensor ThinMatmul.PackedDigit
open ThinMatmul.Panel (indices_nodup)
variable {s p a b c d m n r I V : Nat} {w : Labels s}

theorem rawX_nd (s a I d m n : Nat) : (rawX s a I d m n).Nodup :=
  cross_nodup (groups_nd ..) (indices_nodup _ (List.nodup_finRange _) _)

theorem rawY_nd (s p L I V d m n : Nat) : (rawY s p L I V d m n).Nodup :=
  cross_nodup (groups_nd ..)
    (cross_nodup (List.nodup_finRange _) (indices_nodup _ (cells_nd ..) _))

theorem readX (x : RawX s a I d m n) (hx : x ∈ rawX s a I d m n)
    (y : RawX s a I d m n) (hy : y ∈ rawX s a I d m n)
    (e : heldRead x = heldRead y) : x = y := by
  exact Prod.ext ((copy_eq _ _ (member hx).1 (member hy).1).mp (congrArg Prod.fst e))
    (funext fun i => Fin.ext (congrFun (congrArg Prod.snd e) i))

theorem readY (x : RawY s p b I V d m n) (hx : x ∈ rawY s p b I V d m n)
    (y : RawY s p b I V d m n) (hy : y ∈ rawY s p b I V d m n)
    (e : readerRead x = readerRead y) : x = y := by
  have dot := (dot_eq x.2.1 y.2.1 (fun i => (x.2.2 i).1) (fun i => (y.2.2 i).1)).mp
    (congrArg Prod.fst (congrArg Prod.snd e))
  exact Prod.ext ((copy_eq _ _ (member hx).1 (member hy).1).mp (congrArg Prod.fst e))
    (Prod.ext dot.1 (funext fun i => Prod.ext (congrFun dot.2 i)
      (Fin.ext (congrFun (congrArg Prod.snd (congrArg Prod.snd e)) i))))

theorem putX (a : Nat) (x : BatchCanonical.Held (nextCopies I d m n) s)
    (hx : x ∈ PackedDigit.cross (List.finRange _) (axes s (fun _ => a+1)))
    (y : BatchCanonical.Held (nextCopies I d m n) s)
    (hy : y ∈ PackedDigit.cross (List.finRange _) (axes s (fun _ => a+1)))
    (e : unpackHeld a x = unpackHeld a y) : x = y := by
  refine Prod.ext ((unpackCopy_eq ..).mp (congrArg Prod.fst e)) ?_
  funext i
  have h := congrArg Fin.val (congrFun (congrArg Prod.snd e) i)
  have lx : x.2 i < a+1 := (axes_mem ..).mp (member hx).2 i
  have ly : y.2 i < a+1 := (axes_mem ..).mp (member hy).2 i
  simpa [unpackHeld,lx,ly] using h

theorem putY (hp : 0 < p) (w : Labels s) :
    Function.Injective (unpackReader (I := I) (V := V) (d := d) (m := m) (n := n) hp w) := by
  intro x y e
  exact Prod.ext ((unpackCopy_eq ..).mp (congrArg Prod.fst e))
    (Prod.ext ((unpackDot_eq hp w ..).mp (congrArg Prod.fst (congrArg Prod.snd e)))
      (show x.2.2 = y.2.2 by have h := congrArg Prod.snd (congrArg Prod.snd e); exact h))

end ThinMatmul.Layer.Canonical
