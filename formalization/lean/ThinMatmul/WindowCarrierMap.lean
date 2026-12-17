import ThinMatmul.WindowCarrier

/-!
# Copy addresses at a change of residue system

The same entrance and exit convention works at every boundary,
including when the next partition has a different number of fibers.
-/
namespace ThinMatmul.WindowPower.Partition
open Lean.Grind SpareCopies
universe u
variable {K : Type u} [CommRing K] {X S : Type} {r : Nat}

def along (h : Nat) (a : List (Factor K)) (e : digits a = r)
    (f : coords a → S) (z : cells h a) : Carrier h r S :=
  (cast (congrArg (addresses h) e) (unpack h a z).1,f (unpack h a z).2)

theorem along_pad (h : Nat) (a : List (Factor K)) (e : digits a = r)
    (f : coords a → S) (v : Vec K (Carrier h r S)) :
    Carrier.pad h r v ∘ along (h+1) a e f =
      axes (padding h) a (v ∘ along h a e f) := by
  subst r
  apply by_copies
  intro j
  rcases live_or_spare h _ j with ⟨i,rfl⟩|sp
  · rw [padding_copy]
    funext s
    simp only [readCopy,Function.comp_apply,along,unpack_position,cast_eq,Carrier.live]
  · rw [spare_zero _ _ sp]
    funext s
    simp only [readCopy,Function.comp_apply,along,unpack_position,cast_eq,Carrier.pad,
      Carrier.shrink_spare _ _ _ sp]
    rfl

variable (h : Nat) {a : X → List (Factor K)} (common : ∀ x, digits (a x) = r)
    (p : Partition S (fun x => coords (a x)))

theorem pad (v : Vec K (Carrier h r S)) (x : X) :
    Carrier.pad h r v ∘ (p.padded (h+1) common).put x =
      axes (padding h) (a x) (v ∘ (p.padded h common).put x) :=
  along_pad h (a x) (common x) (p.put x) v

theorem per_copy (F : ∀ x, Op K (coords (a x))) (v : Vec K (Carrier h r S)) (x : X) :
    Carrier.copies h r (p.assemble F) v ∘ (p.padded h common).put x =
      perCopy h (a x) (F x) (v ∘ (p.padded h common).put x) := by
  apply by_copies
  intro j
  rw [perCopy_read]
  funext z
  simp only [readCopy,Function.comp_apply,padded,write,unpack_position,Carrier.copies]
  refine (congrFun (p.restrict F (fun i => v (cast (congrArg (addresses h) (common x)) j,i)) x) z).trans ?_
  apply congrArg (fun y => F x y z)
  funext i
  simp only [Function.comp_apply,write,unpack_position]

end ThinMatmul.WindowPower.Partition
