import SectionThreeHalfBudget
import SectionThreeSeed

/-! Positive continuation value supplies a full coin word. Its suffix
does not alter the scores already earned by a prefix. -/
set_option autoImplicit false
namespace ThinMatmul.Border.Grow.Half
open Paired Fine
open Rate (ell)

theorem wins {gs : Chunks} {f : Tail.Test} {w : List Bool}
    (ok : ∀ z ∈ code gs, Tail.Good (1/2) z) (hf : ∀ b, f b ≤ 1) :
    chance gs f w ≤ 1 ∧ (0 < chance gs f w →
      ∃ y : List Bool, y.length = (code gs).length ∧ 0 < f (w++y)) := by
  constructor
  · exact (run_le ok (fun y _ => hf (w++y))).trans_eq (Tail.constant (1/2) (code gs) 1)
  intro h
  by_contra! bad
  exact (not_le.mpr h) ((run_le ok bad).trans_eq (Tail.constant (1/2) (code gs) 0))

theorem ignore (j : Tail.Mark) (a : Tail.Jobs) (w y : List Bool)
    (len : w.length = (Tail.moves a).length) :
    Tail.bits a (w++y) j = Tail.bits a w j := by
  have eq := Tail.Toss.Root.score_take (Tail.moves a) none (w++y) j
  rw [← len,List.take_left] at eq
  unfold Tail.bits
  rw [eq]

theorem Budget.losses {x δ R : ℝ} {n d q T : ℕ} (h : Budget x δ R n d q T)
    {t : ℕ} (ht : t ≤ q) : (t:ℝ)*(14*Grid.loss (grid (ell x))) ≤ 1/2 := by
  have cost : T*(4*ell x) ≤ T*(4*ell x+1)+(0+0) := by simpa using Nat.mul_le_mul_left T (Nat.le_succ (4*ell x))
  exact (h.local_spec cost (Nat.zero_le n) le_rfl).losses ht

end ThinMatmul.Border.Grow.Half
