import ChainChartSpacePassive

/-! Extend assignments on retained rows to a change of coordinates on
the entire block, including unused rows. A swap only touches a single
fiber of the specified label map. -/
namespace ThinMatmul.LiveChart
open ReaderResidue
open scoped Classical
noncomputable section
variable {A X Y C : Type}

private theorem swaps (p q : A ↪ X) (c : X → C)
    (matchLabel : ∀ a, c (p a) = c (q a)) (l : List A) :
    ∃ e : Equiv.Perm X, (∀ x, c (e x) = c x) ∧ ∀ a ∈ l, e (p a) = q a := by
  induction l with
  | nil => exact ⟨Equiv.refl X,fun _ => rfl,by simp⟩
  | cons a l ih =>
    obtain ⟨e,he,h⟩ := ih
    refine ⟨e.trans (Equiv.swap (e (p a)) (q a)),?_,?_⟩
    · intro x
      rw [Equiv.trans_apply, ← he x]
      by_cases h₁ : e x = e (p a)
      · rw [h₁, Equiv.swap_apply_left,he, matchLabel]
      by_cases h₂ : e x = q a
      · rw [h₂, Equiv.swap_apply_right,he,matchLabel]
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    · intro b hb
      rw [Equiv.trans_apply]
      by_cases eq : b = a
      · rw [eq,Equiv.swap_apply_left]
      have h₁ := h b ((List.mem_cons.mp hb).resolve_left eq)
      rw [Equiv.swap_apply_of_ne_of_ne (fun u => eq (p.injective (e.injective u)))
        (fun u => eq (q.injective (h₁.symm.trans u))),h₁]

def asIso (f : X ≃ Y) : Iso X Y := ⟨f,f.symm,f.symm_apply_apply,f.apply_symm_apply⟩

theorem align (s : Schedule A) (p : A ↪ X) (q : A ↪ Y)
    (c : Y → C) (f : X ≃ Y) (same : ∀ a, c (f (p a)) = c (q a)) :
    ∃ e : Iso X Y, (∀ x, c (e.run x) = c (f x)) ∧ ∀ a, e.run (p a) = q a := by
  obtain ⟨e,he,h⟩ := swaps (p.trans f.toEmbedding) q c same s.entries
  exact ⟨asIso (f.trans e),fun x => he _,fun a => h a (s.covers a)⟩

end
end ThinMatmul.LiveChart
