import ThinMatmul.PackedRestrictionGroup
import ThinMatmul.PackedRestrictionGrid
import ThinMatmul.PackedRestrictionDecode

/-!
The packed restriction for one group in Appendix E. The entry copies
supply all residue triples and a product of evaluation schedules.
The returned copies are all histories, each with the same child tensor
and the three independent reader dots.
-/
namespace ThinMatmul.PackedRestriction
open Lean.Grind MultiTensor
open PackedHistory (Batch Policy all)
universe u
variable {K : Type u} {d B : Nat} {l : List Batch} {L P : Dimensions}
  {T C : Tensor K} {R : Type} [DecidableEq R]
noncomputable section
open Classical

def Tree.byRank [CommRing K] (G : Tree l T C) (policy : Policy R l) (hb : 4 ≤ B)
    (enough : Wide B l d) (small : ∀ b ∈ l, b.s ≤ B) (L : Dimensions) (nd : T.Distinct)
    (r : Rank (auxiliary K B d l L)) :
    Restriction (T.prod (@diag K _ r.Wire r.eq r.wires))
      ((diag K (all l)).prod (C.prod (dots K d L))) :=
  ((Restriction.pass nd).parallel r.formula).thenDo (G.pack policy hb enough small L)

def budget (B d : Nat) (l : List Batch) (P : Dimensions) :=
  (PackedDigit.Sum.schedule B).length ^ l.length * wireCount P d

theorem budget_bound (hb : 4 ≤ B) (d : Nat) (l : List Batch) (P : Dimensions) :
    budget B d l P ≤ ((8*B^4)^3)^l.length * wireCount P d :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (PackedDigit.Sum.testing_packed_digits B (by omega)).1 _)

variable [Field K]

def auxRank (B d : Nat) (l : List Batch) (L P : Dimensions) (q : Points K P)
    (distinct : ∀ a i, i < d → Function.Injective (q a i))
    (room : ∀ a i, i < d → plus (sizes B l) L a i ≤ P a i) :
    Rank (auxiliary K B d l L) :=
  (Rank.direct (tags B l) (tags_nd B l)).prod
    (gridRank (sizes B l) L P q d distinct room)

theorem aux_terms (B d : Nat) (l : List Batch) (L P : Dimensions) (q : Points K P)
    (distinct : ∀ a i, i < d → Function.Injective (q a i))
    (room : ∀ a i, i < d → plus (sizes B l) L a i ≤ P a i) :
    (auxRank B d l L P q distinct room).terms = budget B d l P := by
  exact (Rank.terms_prod (Rank.direct (tags B l) (tags_nd B l))
    (gridRank (sizes B l) L P q d distinct room)).trans
      (show (tags B l).length * (wires P d).length = budget B d l P by
        rw [tags_length,wire_count]; rfl)

/-- A diagonal entry tensor with exactly the prescribed budget suffices
for the convolution and residue part of the group. -/
theorem group (G : Tree l T C) (policy : Policy R l) (hb : 4 ≤ B)
    (enough : Wide B l d) (small : ∀ b ∈ l, b.s ≤ B) (L P : Dimensions)
    (nd : T.Distinct) (q : Points K P)
    (distinct : ∀ a i, i < d → Function.Injective (q a i))
    (room : ∀ a i, i < d → plus (sizes B l) L a i ≤ P a i) :
    let r := auxRank B d l L P q distinct room
    r.terms = budget B d l P ∧ (all l).length = (l.map Batch.M).prod ∧
    Nonempty (Restriction (T.prod (@diag K _ r.Wire r.eq r.wires))
      ((diag K (all l)).prod (C.prod (dots K d L)))) :=
  ⟨aux_terms ..,PackedHistory.all_length l,⟨G.byRank policy hb enough small L nd _⟩⟩

end
end ThinMatmul.PackedRestriction
