import BorderClimb
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ThinMatmul.Border.Dyad
open Refresh Real
variable {r ℓ B P j : ℕ} {groups : List ℕ} {z : Fin 3 → ℝ} {C : ℝ}
variable {H : ℕ → Box} {V W : Box} {l : Script} {v : Box}

def Good (z : Fin 3 → ℝ) (C : ℝ) (ℓ j : ℕ) (x : Fin 3) (l : Script) (w : List Bool) :=
  ∀ i, score i x l w ≤ quota z C ℓ j i ∧ exchanges i x l w ≤ quota z C ℓ j i

open scoped Classical in
def keep (z : Fin 3 → ℝ) (C : ℝ) (ℓ j : ℕ) (x : Fin 3) (l : Script) (w : List Bool) :=
  decide (Good z C ℓ j x l w)

theorem kept {x : Fin 3} {w : List Bool} :
    keep z C ℓ j x l w = true ↔ Good z C ℓ j x l w := by
  simp [keep]

namespace Budget
variable (a : Budget r ℓ groups z C H V W B P)
include a
theorem height (hj : j ∈ groups) (i : Fin 3) : 0 < H j i :=
  lt_of_lt_of_le (by have := a.steps;omega) (a.width _ hj _)

theorem quota_pos (j : ℕ) (i : Fin 3) : 0 ≤ quota z C ℓ j i := by
  have m := a.pos (i+1)
  have n := a.pos (i+2)
  have h : 0 < C := by linarith [a.rate]
  unfold quota targetGain
  positivity

theorem reserve (hj : j ∈ groups) {y : ℝ} (i : Fin 3) (p : 0 < y)
    (e : -logb 2 y ≤ (1+logb 2 (2*r:ℝ))*quota z C ℓ j i) :
    32*(((j*r:ℕ):ℝ)+1) ≤ H j i*y := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (a.size _ hj i) p.le)
  rw [mul_assoc]
  exact le_mul_of_one_le_right (by positivity) (factor_floor p e)

theorem secure (hj : j ∈ groups) (len : l.length = j*r)
    {t : Track l.length} (g : Climb.Plays r l v t) (x : Fin 3)
    (b : List Bool) (live : b ∈ (t.run x).selected (keep z C ℓ j x l)) :
    (t.run x).Axes (H j) b := by
  obtain ⟨live,h⟩ := List.mem_filter.mp live
  have ok := kept.mp h
  have e := g.sync x
  have hr := log_rate a.steps
  refine ⟨live,a.height hj,fun i k hk => (g.bound k hk).trans (a.width _ hj i),?_,?_⟩
  · intro i
    obtain ⟨p,h⟩ := e.score_eq b live i
    conv_lhs => rw [len]
    apply a.reserve hj i p
    have f := e.cost a.steps b live i b ⟨[],by simp⟩
    have k := mul_le_mul_of_nonneg_left (ok i).2 hr
    change -logb 2 (((t.run x).policy ℚ).tree.mass i b) ≤ _
    linarith only [h,f,k,(ok i).1]
  intro i b' h
  conv_lhs => rw [len]
  apply a.reserve hj i ((t.run x).growth_pos b' i)
  refine (e.cost a.steps b live i b' h).trans ?_
  exact (mul_le_mul_of_nonneg_left (ok i).2 hr).trans
    (mul_le_mul_of_nonneg_right (by linarith) (a.quota_pos _ _))

def build (hj : j ∈ groups) (len : l.length = j*r)
    {t : Track l.length} (g : Climb.Plays r l v t) : Pitch (t.v 0) v where
  s := l.length
  S := t.run
  keep x := keep z C ℓ j x l
  start _ := rfl
  away _ := g.last
  initial := t.begin
  H := H j
  secure := a.secure hj len g
end Budget

end ThinMatmul.Border.Dyad
