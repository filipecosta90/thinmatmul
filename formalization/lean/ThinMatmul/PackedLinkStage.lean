import ThinMatmul.PackedLinkSelect
import ThinMatmul.PackedLinkPlan

/-!
From the actual tagged placement to the window operator. The
validation mask fixes every placed vector. Isolation of one history
returns precisely its summand, even when that summand is zero.
-/
namespace ThinMatmul.PackedLink
open Lean.Grind PackedHistory ReaderPolicy
open PackedRestriction (Tag Slot Dot Dimensions insertRow returning)
open BlockVariance BlockVariance.Reader WindowShear SpareCopies Panel
open PackedBranch (Group Job Dots Shapes batches)
universe u
variable {K : Type u} [CommRing K] {s N B : Nat} {bs : List Batch} {l : List (Reader K N)}
noncomputable section
open Classical

variable (hb : 4 ≤ B) (s₀ : Setup l) (P : Policy (Fin s) bs) (a : Fin 3)
    (u : Tag bs × Slot) (n : Nat) (L : Dimensions)
    (v : History bs → Dot → Vec K (Space l))

include hb
theorem vector_decision (w : History bs) (z : Space l)
    (h : vector B s₀ P a u n L v w z ≠ 0) :
    (atSlot s₀ B P a u.2).decision z = some (execute (natural P) w) :=
  recover_exact _ _ _ _ w _ (supports hb s₀ P a u w n L v z h)

theorem placed_keep :
    let S := atSlot s₀ B P a u.2
    S.keep (together B s₀ P a u n L v) = together B s₀ P a u n L v := by
  funext z
  unfold Setup.keep
  split
  · rfl
  · rename_i bad
    symm
    refine (total_congr _ ?_).trans (total_zero _)
    intro w _
    apply Classical.byContradiction
    intro nz
    exact bad (by rw [vector_decision hb s₀ P a u n L v w z nz]; rfl)

theorem isolate (w : History bs) :
    let S := atSlot s₀ B P a u.2
    S.isolate w (together B s₀ P a u n L v) = vector B s₀ P a u n L v w := by
  funext z
  change (if (atSlot s₀ B P a u.2).decision z = some (execute (natural P) w) then
      together B s₀ P a u n L v z else 0) = _
  split
  · rename_i eq
    refine Eq.trans ?_ ((total_delta _ (all_nd bs) w _).trans (ite_eq_left (mem_all w)))
    apply total_congr
    intro w' _
    by_cases h : w = w'
    · rw [ite_eq_left h,h]
    · rw [ite_eq_right h]
      apply Classical.byContradiction
      intro nz
      exact h (execute_injective (natural P) (Option.some.inj
        (eq.symm.trans (vector_decision hb s₀ P a u n L v w' z nz))))
  · rename_i eq
    exact (Classical.byContradiction fun nz =>
      eq (vector_decision hb s₀ P a u n L v w z nz)).symm

theorem stage (r : (atSlot s₀ B P a u.2).control.Cuts) :
    let S := atSlot s₀ B P a u.2
    let V := vector B s₀ P a u n L v
    Stage.original r.stages (together B s₀ P a u n L v) =
      fun z => total (all bs) (fun w => S.branch w (V w) z) := by
  rw [r.correct]
  exact sum hb s₀ P a u n L v

variable {H : Nat} {V : Dots} {blocks : List (List Job)} {F G : Shapes s}

def groupVector (B : Nat) (s₀ : Setup l) (g : Group s H blocks V F G) (a : Fin 3)
    (u : Tag (batches blocks) × Slot) (n : Nat) (L : Dimensions)
    (v : History (batches blocks) → Dot → Vec K (Space l)) (w : History (batches blocks)) :
    Vec K (Space l) := fun z =>
  if groupTest a (s₀.layout.bits (coordLabels (roots l) z)) g w 0 then
    total (returning n L a) (fun d => insertRow B a w d u * v w d z) else 0

omit hb in
theorem group_vector_eq (B : Nat) (g : Group s H blocks V F G)
    (t : Tag (batches blocks) × Slot)
    (data : History (batches blocks) → Dot → Vec K (Space l)) :
    groupVector B s₀ g a t n L data = vector B s₀ g.policy a t n L data := by
  funext w z
  unfold groupVector vector weight
  simp only [group_iff,PackedRestriction.locate,classes_iff]
  split
  · rfl
  · simp only [Semiring.zero_mul,total_zero]

theorem group_stages (g : Group s H blocks V F G) (t : Tag (batches blocks) × Slot)
    (data : History (batches blocks) → Dot → Vec K (Space l))
    (r : (atSlot s₀ B g.policy a t.2).control.Cuts) :
    let S := atSlot s₀ B g.policy a t.2
    let y := groupVector B s₀ g a t n L data
    (∀ w, S.Supports w (y w)) ∧
    Stage.original r.stages (fun z => total (all (batches blocks)) (fun w => y w z)) =
      fun z => total (all (batches blocks)) (fun w => S.branch w (y w) z) := by
  rw [group_vector_eq]
  exact ⟨fun w => supports hb s₀ g.policy a t w n L data,stage hb s₀ g.policy a t n L data r⟩

end
end ThinMatmul.PackedLink
