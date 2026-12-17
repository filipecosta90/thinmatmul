import ThinMatmul.PackedLinkOccupied

/-!
Appendices E and F. At a fixed residue copy and convolution position
the incoming row is a selection from the returned dots and history
copies. The actual binary branch classes of the group suffice to run
one sequence of windows for the simultaneous placement.
-/
namespace ThinMatmul.PackedLink
open Lean.Grind PackedHistory ReaderPolicy
open PackedRestriction (Tag Slot Dot Dimensions returning)
open BlockVariance BlockVariance.Reader WindowShear SpareCopies Panel
open PackedBranch (Group Job Dots Shapes batches)
universe u
variable {K : Type u} [CommRing K] {s N B H : Nat} {l : List (Reader K N)}
    {V : Dots} {blocks : List (List Job)} {F G : Shapes s}

noncomputable def entrance (B : Nat) (s₀ : Setup l) (g : Group s H blocks V F G)
    (a : Fin 3) (t : Tag (batches blocks) × Slot) (n : Nat) (L : Dimensions)
    (data : History (batches blocks) → Dot → Vec K (Space l)) : Vec K (Space l) :=
  fun z => total (all (batches blocks)) fun w => groupVector B s₀ g a t n L data w z

theorem packed_window (hb : 4 ≤ B) (s₀ : Setup l) (g : Group s H blocks V F G)
    (a : Fin 3) (t : Tag (batches blocks) × Slot) (n : Nat) (L : Dimensions)
    (r : (atSlot s₀ B g.policy a t.2).control.Cuts) :
    let S := atSlot s₀ B g.policy a t.2
    let E := entrance B s₀ g a t n L
    let Y := groupVector B s₀ g a t n L
    (∀ z, (∀ v, E v z = 0) ∨ ∃ w, ∃ d ∈ returning n L a, ∀ v, E v z = v w d z) ∧
    ∀ data, S.keep (E data) = E data ∧
      (∀ w, S.isolate w (E data) = Y data w) ∧
      Stage.original r.stages (E data) =
        fun z => total (all (batches blocks)) (fun w => S.branch w (Y data w) z) := by
  have eq : entrance B s₀ g a t n L = together B s₀ g.policy a t n L := by
    funext data
    unfold entrance
    rw [group_vector_eq]
    rfl
  dsimp only
  rw [eq]
  refine ⟨selection s₀ g.policy a t n L hb,fun data => ?_⟩
  rw [group_vector_eq]
  exact ⟨placed_keep hb s₀ _ _ _ _ _ _,isolate hb s₀ _ _ _ _ _ _,stage hb s₀ _ _ _ _ _ _ r⟩

end ThinMatmul.PackedLink
