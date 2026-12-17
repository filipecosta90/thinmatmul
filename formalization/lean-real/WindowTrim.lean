import WindowBitReceipt

/-! A dormant band may have no time index in its domain. Use the first
point after the high endpoint as its unique empty lower-end code. Both
the edge relation and the inclusive cache relation are unchanged. -/
set_option autoImplicit false
namespace ThinMatmul.BudgetTransfer.Flat
open WindowPower
variable {I x y k m n d C s : ℕ} {S : Type}

def Mask.trim (b : Mask s) := { b with lo := min b.lo (b.hi+1) }

def normalized (b : Band S ℝ) := { b with lo := min b.lo (b.hi+1) }

theorem trimmed_active (b : Band S ℝ) (j : ℕ) :
    (normalized b).Active j ↔ b.Active j := by unfold normalized Band.Active;dsimp;omega

theorem trimmed_cache (b : Band S ℝ) (j : ℕ) :
    ((normalized b).lo ≤ j ∧ j ≤ (normalized b).hi) ↔ b.lo ≤ j ∧ j ≤ b.hi := by
  unfold normalized;dsimp;omega

theorem trimmed_grade (b : Band S ℝ) (xs : List S) (h : GradeLaw n d C b xs) :
    GradeLaw n d C (normalized b) xs := by
  induction h with
  | zero l h => exact .zero l h
  | array l g few small h => exact .array l g few small h
  | append _ _ a b => exact .append a b
  | perm _ p a => exact .perm a p

namespace Data
variable (a : Data I x y k m)
def trim := {a with tests := a.tests.map Mask.trim}

theorem bands_trim : a.trim.bands = a.bands.map normalized := by
  simp only [trim,bands,bs,List.map_map];rfl

theorem payload_trim : a.trim.payload = a.payload := by
  simp only [trim,payload,Payload.grades,List.flatMap_map];rfl

theorem valid_trim (h : a.Valid n d C) : a.trim.Valid n d C := by
  refine ⟨h.hm,h.single,?_,?_,h.pad,h.fits,h.growth,h.positive,?_,h.fan,h.steps,?_,
    h.size,h.work,h.X,h.Y,h.Z,h.scale⟩
  · rw [bands_trim]
    constructor
    · intro b hb j f hj active s
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
      exact h.covers.1 c hc j f hj ((trimmed_active _ _).mp active) s
    · intro j hj
      obtain ⟨c,hc,active,charge⟩ := h.covers.2 j hj
      exact ⟨_,List.mem_map_of_mem hc,(trimmed_active c j).mpr active,charge⟩
  · rw [bands_trim]
    intro b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    exact h.last c hc
  · rw [bands_trim]
    intro b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    exact trimmed_grade _ _ (h.grades c hc)
  · rw [bands_trim]
    have hq : WindowPower.budget (a.bands.map normalized) = WindowPower.budget a.bands := by
      unfold WindowPower.budget
      rw [List.map_map];rfl
    erw [hq];exact h.weight

end Data
end ThinMatmul.BudgetTransfer.Flat
