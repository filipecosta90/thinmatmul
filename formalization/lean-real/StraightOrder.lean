import StraightSteps
import StraightPermute

namespace ThinMatmul.Aspect
open Straight (MM)
open Scale

theorem Circuit.reorder {s : Size} {a b c w : ℝ} (h : Circuit s w)
    (p : [a,b,c].Perm [s.a,s.b,s.c]) :
    ∃ P : MM (side a) (side b) (side c), P.Correct ∧ (P.work:ℝ) ≤ 2^(w+3) := by
  obtain ⟨e,Q,v,t⟩ := h
  obtain ⟨P,ok,_,charge⟩ := Straight.Bilinear.permute v (p.map side)
  refine ⟨P,ok,?_⟩
  apply (Nat.cast_le (α:=ℝ) |>.mpr charge).trans
  push_cast
  have a := s.pair.trans (exp_mono (show s.a+s.b+2 ≤ w+2 by linarith))
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2)] at a ⊢
  norm_num at a ⊢
  linarith [show 0 ≤ (2:ℝ)^w by positivity]

theorem all_shapes {A K : ℝ} {N : ℕ} (hp : 0<K) (ha : 0≤A)
    (copies : Supply K A N) :
    ∃ D : ℝ, ∀ (s : Size) (a b c : ℝ), [a,b,c].Perm [s.a,s.b,s.c] →
      ∃ P : MM (side a) (side b) (side c),
        P.Correct ∧ (P.work:ℝ) ≤ 2^(s.x+D*(1+s.err)) := by
  obtain ⟨B,R⟩ := rules hp ha copies
  refine ⟨3*(40*(A+4)+7+1)*(B+4)+3,?_⟩
  intro s a b c p
  obtain ⟨P,ok,bound⟩ := (growing R s).reorder p
  exact ⟨P,ok,bound.trans (exp_mono (by linarith [s.err_nonneg]))⟩

end ThinMatmul.Aspect
