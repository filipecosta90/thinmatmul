import ThinMatmul.PackedLinkPlacement

/-!
The simultaneous insertion is a coordinate selection. A leg slot
has no source, or reads a single value with coefficient one. This
remains true after the local residue restrictions.
-/
namespace ThinMatmul.PackedLink
open Lean.Grind PackedHistory ReaderPolicy
open PackedRestriction (Tag Slot Dot Dimensions insertRow locate returning mark)
open BlockVariance BlockVariance.Reader WindowShear SpareCopies Panel
universe u
variable {K : Type u} [CommRing K] {s N B : Nat} {bs : List Batch} {l : List (Reader K N)}
noncomputable section
open Classical

private theorem indicator (x y : K) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    x*y = 0 ∨ x*y = 1 := by
  rcases hx with rfl|rfl <;> simp [Semiring.zero_mul,Semiring.one_mul,hy]

private theorem delta_bit {I : Type} [DecidableEq I] (x y : I) :
    (MultiTensor.delta x y : K) = 0 ∨ (MultiTensor.delta x y : K) = 1 := by
  unfold MultiTensor.delta; split <;> simp

theorem mark_bit (B : Nat) (a : Fin 3) (u : Slot) (p : PackedHistory.Columns)
    (w : History bs) (v : Tag bs) :
    (mark B a u p w v : K) = 0 ∨ (mark B a u p w v : K) = 1 := by
  induction bs generalizing p with
  | nil => exact .inr rfl
  | cons b bs ih =>
    obtain ⟨r,w⟩ := w
    obtain ⟨t,v⟩ := v
    rw [mark]
    apply indicator _ _ _ (ih _ w v)
    unfold PackedRestriction.perLeg
    split
    · exact delta_bit _ _
    · split <;> exact delta_bit _ _

variable (s₀ : Setup l) (P : Policy (Fin s) bs) (a : Fin 3)
    (u : Tag bs × Slot) (n : Nat) (L : Dimensions)
    (v : History bs → Dot → Vec K (Space l))

theorem weight_bit (B : Nat) (w : History bs) (d : Dot) (z : Space l) :
    weight B s₀ P a u w d z = 0 ∨ weight B s₀ P a u w d z = 1 := by
  unfold weight
  split
  · exact indicator _ _ (mark_bit _ _ _ _ _ _) (delta_bit _ _)
  · exact .inl rfl

def together (B : Nat) (s₀ : Setup l) (P : Policy (Fin s) bs) (a : Fin 3)
    (u : Tag bs × Slot) (n : Nat) (L : Dimensions)
    (v : History bs → Dot → Vec K (Space l)) : Vec K (Space l) :=
  fun z => total (all bs) fun w => vector B s₀ P a u n L v w z

theorem chosen (hb : 4 ≤ B) (w : History bs) (d : Dot) (hd : d ∈ returning n L a)
    (z : Space l) (nz : weight B s₀ P a u w d z ≠ 0) :
    together B s₀ P a u n L v z = v w d z := by
  unfold together
  refine Eq.trans ?_ ((total_delta _ (all_nd bs) w (v w d z)).trans (ite_eq_left (mem_all w)))
  apply total_congr
  intro r _
  unfold vector
  by_cases eq : w = r
  · obtain rfl := eq
    rw [ite_eq_left rfl]
    have nd : (returning n L a).Nodup :=
      PackedDigit.cross_nodup (PackedRestriction.box_nd _ _) (PackedRestriction.box_nd _ _)
    refine Eq.trans ?_ ((total_delta _ nd d _).trans (ite_eq_left hd))
    apply total_congr
    intro e _
    by_cases hh : d = e
    · obtain rfl := hh
      rw [ite_eq_left rfl,(weight_bit s₀ P a u B w d z).resolve_left nz,Semiring.one_mul]
    · have zero : weight B s₀ P a u w e z = 0 := Classical.byContradiction fun h =>
        hh (disjoint hb s₀ P a u w d z nz h).2
      rw [ite_eq_right hh,zero,Semiring.zero_mul]
  · rw [ite_eq_right eq]
    refine (total_congr _ ?_).trans (total_zero _)
    intro e _
    have zero : weight B s₀ P a u r e z = 0 := Classical.byContradiction fun h =>
      eq (disjoint hb s₀ P a u w d z nz h).1
    rw [zero,Semiring.zero_mul]

/-- The selection depends only on the address. Its choice of source
is independent of the input values. -/
theorem selection (hb : 4 ≤ B) (z : Space l) :
    (∀ v, together B s₀ P a u n L v z = 0) ∨
      ∃ w : History bs, ∃ d ∈ returning n L a,
        ∀ v, together B s₀ P a u n L v z = v w d z := by
  by_cases has : ∃ w : History bs, ∃ d ∈ returning n L a, weight B s₀ P a u w d z ≠ 0
  · obtain ⟨w,d,hd,nz⟩ := has
    exact .inr ⟨w,d,hd,fun v => chosen s₀ P a u n L v hb w d hd z nz⟩
  · left
    intro v
    refine (total_congr _ ?_).trans (total_zero _)
    intro w _
    refine (total_congr _ ?_).trans (total_zero _)
    intro d hd
    have zero : weight B s₀ P a u w d z = 0 :=
      Classical.byContradiction fun h => has ⟨w,d,hd,h⟩
    rw [zero,Semiring.zero_mul]

end
end ThinMatmul.PackedLink
