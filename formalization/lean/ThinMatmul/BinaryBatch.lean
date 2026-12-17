import ThinMatmul.BinaryRestriction

/-!
# Companion Lemma D.1 for the two diagonal blocks

A copy group reserves one full schedule of tags and evaluation
points. The reader dot changes by the ordinary and exchanged
multiplicities p+2 and 1. The final identity is a restriction of
the canonical parent, so it composes with subsequent batches.
-/
namespace ThinMatmul.BinaryBatch
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.PackedDigit
open ThinMatmul.Interpolate ThinMatmul.BatchRestriction
open ThinMatmul.BatchCanonical (Held state roots nextCopies unpackHeld unpackCopy
  unpackCopy_eq heldRead outputs_nd unpackHeld_member)
universe u
variable {K : Type u} [Field K] {s p a b c d m n r I V : Nat} {w : Labels s}

def children (K : Type u) [Field K] (I V p a b c d m n : Nat) (w : Labels s) :=
  state K (nextCopies I d m n) (nextDot V p d n w) s (fun _ => a+1)
    (sourceLength a b c ∘ w) (targetLength a b c ∘ w) (fun i => decide (w i = 3))

theorem result_distinct (a b c I V p d m n : Nat) (w : Labels s) :
    (result K p a b c I V d m n w).Distinct :=
  ⟨cross_nodup (outputs_nd ..) (Panel.indices_nodup _ (List.nodup_finRange _) _),
    cross_nodup (outputs_nd ..) (cross_nodup (layout_nd ..) (axes_nodup _)),
    cross_nodup (outputs_nd ..) (cross_nodup (layout_nd ..) (axes_nodup _))⟩

def unpackDot (w : Labels s) (j : Fin (nextDot V p d n w)) : Dot V p s d n :=
  Panel.pick (layout V p d n w) (Nat.le_of_eq (layout_size ..).symm) j

theorem unpackDot_eq (w : Labels s) (i j : Fin (nextDot V p d n w)) :
    unpackDot w i = unpackDot w j ↔ i = j := by
  unfold unpackDot Panel.pick
  rw [(layout_nd ..).getElem_inj,Fin.ext_iff]

def unpackReader (w : Labels s)
    (x : BatchCanonical.Reader (nextCopies I d m n) (nextDot V p d n w) s) :
    Reader s p I V d m n := (unpackCopy x.1,unpackDot w x.2.1,x.2.2)

theorem unpackReader_member (w : Labels s) (f : Fin 4 → Nat)
    (x : BatchCanonical.Reader (nextCopies I d m n) (nextDot V p d n w) s)
    (hx : x.2.2 ∈ axes s (f ∘ w)) : unpackReader w x ∈ readers I V p d m n w f :=
  mem_pair (List.getElem_mem _) (mem_pair (List.getElem_mem _) hx)

theorem target_eq (w : Labels s)
    (x : Held (nextCopies I d m n) s)
    (y z : BatchCanonical.Reader (nextCopies I d m n) (nextDot V p d n w) s)
    (hx : x.2 ∈ axes s (fun _ => a+1)) :
    (result K p a b c I V d m n w).coeff
      (unpackHeld a x) (unpackReader w y) (unpackReader w z) =
    (children K I V p a b c d m n w).coeff x y z := by
  simp only [result,unpackHeld,unpackReader,children,state,unpackCopy_eq,unpackDot_eq]
  split
  · unfold convolutionBlocks BatchCanonical.convolution prod
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext i
    have h : x.2 i < a+1 := (axes_mem ..).mp hx i
    by_cases e : w i = 3 <;> simp [h,e,eq_comm,Nat.add_comm]
  · rfl

noncomputable def target (K : Type u) [Field K] (a b c I V p d m n : Nat) (w : Labels s) :
    Restriction (result K p a b c I V d m n w) (children K I V p a b c d m n w) := by
  let A := result K p a b c I V d m n w
  let B := children K I V p a b c d m n w
  letI : DecidableEq A.X := Classical.typeDecidableEq _
  letI : DecidableEq A.Y := Classical.typeDecidableEq _
  letI : DecidableEq A.Z := Classical.typeDecidableEq _
  let da : A.Distinct := result_distinct ..
  let l : B.X → A.X := unpackHeld (s := s) (I := I) (d := d) (m := m) (n := n) a
  let u : B.Y → A.Y := unpackReader (I := I) (V := V) (p := p) (d := d) (m := m) (n := n) w
  let v : B.Z → A.Z := u
  refine ⟨route A B l u v,route_valid (A := A) (B := B) da l u v ?_ ?_ ?_ ?_⟩
  · exact fun x _ => unpackHeld_member a x
  · exact fun y h => unpackReader_member w (sourceLength a b c) y (member (member h).2).2
  · exact fun z h => unpackReader_member w (targetLength a b c) z (member (member h).2).2
  · exact fun x hx y _ z _ => target_eq w x y z (member hx).2

variable (A : Laws K p a b c r) (I V : Nat) (q : Fin (m+n-1) → K)
    (distinct : Function.Injective q) (hw : Binary w)

noncomputable def selected (S : Selection w d m) :
    Restriction (roots K I V s a b r) (children K I V p a b c d m n w) :=
  ((BatchCanonical.source K I V s p a b r d m n).thenDo
    ⟨_,valid A S I V hw q distinct⟩).thenDo (target K a b c I V p d m n w)

include A distinct hw

theorem batch (room : m^d ≤ (typeWords w).length) :
    1 ≤ T d m n ∧ T d m n ≤ (8*d*(max m n)^2+1)^3 ∧
    nextCopies I d m n = m^d * (I / (T d m n * (m+n-1)^d)) ∧
    nextDot V p d n w = V / (p+1)^s * n^d * (p+2)^((List.ofFn w).count 0) ∧
    Nonempty (Restriction (roots K I V s a b r) (children K I V p a b c d m n w)) := by
  obtain ⟨S⟩ := Interpolate.select w room
  exact ⟨(T_bounds ..).1,(T_bounds ..).2,rfl,rfl,⟨selected A I V q distinct hw S⟩⟩

end ThinMatmul.BinaryBatch
