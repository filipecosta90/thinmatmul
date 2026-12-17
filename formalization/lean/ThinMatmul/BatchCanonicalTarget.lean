import ThinMatmul.MultiRules
import ThinMatmul.BatchCanonical

/-!
# Reindexing the independent outputs

Both readers enumerate the same returned dot schedule. All three
legs use the same ordering of copies. The coefficient words are
already in the order given by the prototype.
-/

namespace ThinMatmul.BatchCanonical
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.PackedDigit
open ThinMatmul.BatchRestriction ThinMatmul.Interpolate ThinMatmul.DisjointRecovery
universe u
variable {K : Type u} [Field K] {s I V d m n p a b c : Nat} {w : Labels s}

theorem outputs_nd (I d m n : Nat) : (outputs I d m n).Nodup :=
  cross_nodup (List.nodup_finRange _)
    (Panel.indices_nodup _ (List.nodup_finRange _) _)

theorem outputs_length (I d m n : Nat) : (outputs I d m n).length = nextCopies I d m n := by
  rw [outputs,cross_length,List.length_finRange,Panel.indices_size,Schedule.size_fin,Nat.mul_comm]
  rfl

theorem returned_nd (V d n : Nat) (hp : 0 < p) (w : Labels s) :
    (returned V d n hp w).Nodup := (group_sizes 0 V d 0 n hp w).2.2.2.2.1

theorem returned_length (V d n : Nat) (hp : 0 < p) (w : Labels s) :
    (returned V d n hp w).length = nextDot V p d n w :=
  (group_sizes 0 V d 0 n hp w).2.2.2.2.2

theorem result_distinct (a b c I V d m n : Nat) (hp : 0 < p) (w : Labels s) :
    (result K a b c I V d m n hp w).Distinct :=
  ⟨cross_nodup (outputs_nd ..) (Panel.indices_nodup _ (List.nodup_finRange _) _),
    cross_nodup (outputs_nd ..) (cross_nodup (returned_nd ..) (axes_nodup _)),
    cross_nodup (outputs_nd ..) (cross_nodup (returned_nd ..) (axes_nodup _))⟩

def unpackCopy (j : Fin (nextCopies I d m n)) : OutputCopy I d m n :=
  Panel.pick (outputs I d m n) (Nat.le_of_eq (outputs_length ..).symm) j

def unpackDot (hp : 0 < p) (w : Labels s) (j : Fin (nextDot V p d n w)) : OutputDot V p s d n :=
  Panel.pick (returned V d n hp w) (Nat.le_of_eq (returned_length ..).symm) j

theorem unpackCopy_eq (i j : Fin (nextCopies I d m n)) :
    unpackCopy i = unpackCopy j ↔ i = j := by
  change (outputs I d m n)[i.val]'_ = (outputs I d m n)[j.val]'_ ↔ _
  rw [(outputs_nd ..).getElem_inj,Fin.ext_iff]

theorem unpackDot_eq (hp : 0 < p) (w : Labels s) (i j : Fin (nextDot V p d n w)) :
    unpackDot hp w i = unpackDot hp w j ↔ i = j := by
  unfold unpackDot Panel.pick
  rw [(returned_nd ..).getElem_inj,Fin.ext_iff]

def unpackHeld (a : Nat) (x : Held (nextCopies I d m n) s) : ChildX s a I d m n :=
  (unpackCopy x.1, fun i => if h : x.2 i < a+1 then ⟨x.2 i,h⟩ else 0)

def unpackReader (hp : 0 < p) (w : Labels s)
    (x : Reader (nextCopies I d m n) (nextDot V p d n w) s) : ChildY s p I V d m n :=
  (unpackCopy x.1,unpackDot hp w x.2.1,x.2.2)

theorem unpackHeld_member (a : Nat) (x : Held (nextCopies I d m n) s) :
    unpackHeld a x ∈ childX s a I d m n :=
  mem_pair (List.getElem_mem _) (Panel.indices_cover ..)

theorem unpackReader_member (hp : 0 < p) (w : Labels s) (f : Fin 4 → Nat)
    (x : Reader (nextCopies I d m n) (nextDot V p d n w) s)
    (hx : x.2.2 ∈ axes s (f ∘ w)) :
    unpackReader hp w x ∈ childY I V d m n hp w f :=
  mem_pair (List.getElem_mem _) (mem_pair (List.getElem_mem _) hx)

theorem target_eq (hp : 0 < p) (w : Labels s)
    (x : Held (nextCopies I d m n) s)
    (y z : Reader (nextCopies I d m n) (nextDot V p d n w) s)
    (hx : x.2 ∈ axes s (fun _ => a+1)) :
    (result K a b c I V d m n hp w).coeff
      (unpackHeld a x) (unpackReader hp w y) (unpackReader hp w z) =
    (children K I V p a b c d m n w).coeff x y z := by
  simp only [result,unpackHeld,unpackReader,children,state,unpackCopy_eq,unpackDot_eq]
  split
  · unfold convolutionBlocks convolution prod
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext i
    have h : x.2 i < a+1 := (axes_mem ..).mp hx i
    by_cases e : w i = 3 <;> simp [h,e,eq_comm,Nat.add_comm]
  · rfl

noncomputable def target (K : Type u) [Field K] (a b c I V d m n : Nat) (hp : 0 < p)
    (w : Labels s) :
    Restriction (result K a b c I V d m n hp w) (children K I V p a b c d m n w) := by
  let A := result K a b c I V d m n hp w
  let B := children K I V p a b c d m n w
  letI : DecidableEq A.X := Classical.typeDecidableEq _
  letI : DecidableEq A.Y := Classical.typeDecidableEq _
  letI : DecidableEq A.Z := Classical.typeDecidableEq _
  have da : A.Distinct := result_distinct ..
  let l : B.X → A.X := unpackHeld (s := s) (I := I) (d := d) (m := m) (n := n) a
  let u : B.Y → A.Y := unpackReader (I := I) (V := V) (d := d) (m := m) (n := n) hp w
  let v : B.Z → A.Z := u
  refine ⟨route A B l u v,route_valid (A := A) (B := B) da l u v ?_ ?_ ?_ ?_⟩
  · exact fun x _ => unpackHeld_member a x
  · exact fun y h => unpackReader_member hp w (sourceLength a b c) y (member (member h).2).2
  · exact fun z h => unpackReader_member hp w (targetLength a b c) z (member (member h).2).2
  · exact fun x hx y _ z _ => target_eq hp w x y z (member hx).2

end ThinMatmul.BatchCanonical
