import ThinMatmul.ReaderPolicyPadding
import ThinMatmul.PackedRestrictionAux

/-!
# No new residue copies for vacant slots

At a size-zero batch all three residues vanish. Extend a tag by
the zero triple at that position, retaining the original tag list
size. All three leg maps on the original slots are unchanged.
-/
namespace ThinMatmul.ReaderPolicy.Padding
open Lean.Grind PackedHistory
open PackedRestriction (Tag tags Slot Dot mark perLeg place insertRow)
universe u
variable {K : Type u} [CommRing K] {B : Nat} {l l' : List Batch} {b : Batch}

def zeroTag : PackedDigit.Triple := (0,0,0)

theorem zero_mem (hb : 4 ≤ B) : zeroTag ∈ PackedDigit.Sum.schedule B := by
  have h := PackedDigit.Sum.correct B (by omega) [] (by simp) (by simp)
  have eq : PackedDigit.Sum.residues B [] = zeroTag := by
    simp [PackedDigit.Sum.residues,PackedDigit.Sum.leg,PackedDigit.Sum.numerator,
      zeroTag]
  rw [PackedDigit.Sum.test,eq] at h
  apply List.count_pos_iff.mp
  rw [h]; decide

def tag : {l l' : List Batch} → Padding l l' → Tag l → Tag l'
  | _,_,.nil,_ => ()
  | _,_,.keep _ p,(x,xs) => (x,tag p xs)
  | _,_,.skip _ p,t => (zeroTag,tag p t)

variable (p : Padding l l')

theorem tag_injective : Function.Injective p.tag := by
  induction p with
  | nil => intro x y _; cases x; cases y; rfl
  | keep b p ih =>
    rintro ⟨x,xs⟩ ⟨y,ys⟩ e
    exact Prod.ext (Prod.mk.inj e).1 (ih (Prod.mk.inj e).2)
  | skip _ p ih => exact fun _ _ e => ih (Prod.mk.inj e).2

theorem tag_mem (hb : 4 ≤ B) (t : Tag l) (ht : t ∈ tags B l) :
    p.tag t ∈ tags B l' := by
  induction p with
  | nil => exact List.mem_cons_self
  | keep b p ih =>
    obtain ⟨x,xs⟩ := t
    rw [tags,PackedDigit.mem_cross] at ht
    exact PackedDigit.mem_cross.mpr ⟨ht.1,ih xs ht.2⟩
  | skip _ p ih => exact PackedDigit.mem_cross.mpr ⟨zero_mem hb,ih t ht⟩

theorem tag_count (B : Nat) :
    ((tags B l).map p.tag).Nodup ∧
      ((tags B l).map p.tag).length = (PackedDigit.Sum.schedule B).length ^ l.length :=
  ⟨List.Pairwise.map _ (fun _ _ ne eq => ne (p.tag_injective eq)) (PackedRestriction.tags_nd _ _),
    (List.length_map _).trans (PackedRestriction.tags_length _ _)⟩

include p in
theorem perLeg_eq (B : Nat) (a : Fin 3) (z : PackedHistory.Columns) (r : Rank b)
    (u : Slot) (v : PackedDigit.Triple) :
    (perLeg B l' a z r u v : K) = perLeg B l a z r u v := by
  unfold perLeg xTerm yTerm zTerm ts
  simp only [p.lengths_eq]

theorem perLeg_zero (B : Nat) (a leg : Fin 3) (bs : List Batch)
    (z : PackedHistory.Columns) (u : Slot) :
    (perLeg B bs a z (only leg) u zeroTag : K) = 1 := by
  have e (f : Nat → Term) : residue B (vacant leg) f = 0 := by
    change localLeg B ((List.range 0).map f) % PackedDigit.Sum.modulus B = 0
    simp [localLeg,aggregate]
  simp [perLeg,e,MultiTensor.delta,zeroTag]

theorem push_zero (B : Nat) (leg : Fin 3) (z : PackedHistory.Columns) :
    push B z (only leg) = z := by
  funext a i
  simp [push,chunk,width,vacant,first]

theorem mark_eq (B : Nat) (a : Fin 3) (z : PackedHistory.Columns) (u : Slot)
    (w : History l) (t : Tag l) :
    (mark B a u z (p.lift w) (p.tag t) : K) = mark B a u z w t := by
  induction p generalizing z with
  | nil => rfl
  | keep b p ih =>
    obtain ⟨r,w⟩ := w
    obtain ⟨v,t⟩ := t
    rw [lift,tag,mark,mark,p.perLeg_eq,ih]
  | skip leg p ih =>
    rw [lift,tag,mark,perLeg_zero,Semiring.one_mul,push_zero,ih]

theorem place_eq (B : Nat) (a : Fin 3) (w : History l) (d : Dot) :
    place B (p.lift w) a d = place B w a d := by
  unfold place
  rw [p.numbers_lift]

theorem insert_eq (B : Nat) (a : Fin 3) (w : History l) (d : Dot)
    (t : Tag l) (u : Slot) :
    (insertRow B a (p.lift w) d (p.tag t,u) : K) = insertRow B a w d (t,u) := by
  unfold insertRow
  rw [p.place_eq,p.mark_eq]

end ThinMatmul.ReaderPolicy.Padding
