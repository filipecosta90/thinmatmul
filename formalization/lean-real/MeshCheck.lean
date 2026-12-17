import MeshParse

/-! The final guards apply to every surviving record, even on
unsuccessful attempts to improve a previously selected script. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh
open Scale
open Splits.Mesh (Guard makeSize emit)
open ShortListScale (Φ)
open Population (r ell)
open SingleRun (loan)
open ThinMatmul.Shape (gain)
variable {a b c n d i j k M B : ℕ} {s : Size}
open Splits.Mesh (accept accept_iff)
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

def Short (M : ℕ) (p : Recipe a b c) :=
  p.length ≤ 11 ∧ ∀ t ∈ p.args, t ≤ M

theorem read_some {p : Recipe a b c} {l : List Token} (h : read M a b c l = some p) :
    Short M p := by
  unfold read at h
  cases e : parse M l with
  | none => simp [e] at h
  | some t =>
    rcases t with ⟨i,j,k,v⟩
    rw [e] at h
    by_cases eq : i=a ∧ j=b ∧ k=c
    · obtain ⟨rfl,rfl,rfl⟩ := eq
      by_cases sm : v.length ≤ 11 ∧ ∀ t ∈ v.args, t ≤ M
      · simp only [ite_eq_left sm] at h
        have g : v = p := by simpa [sm,sm.1,sm.2] using h
        exact g ▸ sm
      · simp [sm] at h
    · simp [eq] at h

theorem read_of {p : Recipe a b c} {l : List Token} (h : parse M l = some ⟨a,b,c,p⟩)
    (sm : Short M p) : read M a b c l = some p := by
  simp [read,h,sm.1]
  exact sm.2

end ThinMatmul.Aspect.Mesh
