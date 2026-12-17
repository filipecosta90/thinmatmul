import StraightPack
import StraightOrder
import StraightTotal

namespace ThinMatmul.Aspect.Scale
open ShortListScale (Φ)
open Shape (gain)
open Real (sqrt)
open GroupedCopies (Target)
open IntegralPlain (Compiled)
open IntegralList (Piece)
noncomputable section
variable {s : Size} {C A N n d : ℕ}

local instance {I x y k : ℕ} : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem Itinerary.independent (u : Itinerary s C A n d) (hn : 513 ≤ n) (hd : Φ n ≤ d) :
    Nonempty (Independent s C ((A:ℝ)+3*C+100000) n d) := by
  obtain ⟨⟨xy,yk,xk⟩,ps,ok⟩ := compile_orders hn u.brief
    (fun _ _ _ R small => u.pack hn hd R small)
  obtain ⟨P,good,cost⟩ := total_work (C:=C) hn hd ok xy yk xk
  have hd₀ : (0:ℝ) ≤ d := by positivity
  have fee : (A:ℝ)*d ≤ ((A:ℝ)+3*C+100000)*d :=
    mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) C]) hd₀
  refine ⟨⟨u.num,u.width,P,good,?_,?_,?_,?_⟩⟩
  · exact (exp_mono (sub_le_sub_left fee _)).trans u.issued
  · intro i
    exact (exp_mono (sub_le_sub_left fee _)).trans (u.low i)
  · intro i
    exact (u.high i).trans (exp_mono (add_le_add_right fee _))
  · exact cost.trans (exp_mono (add_le_add_right
      (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) A]) hd₀) _))

theorem supply_of_itinerary
    (made : ∀ (s : Size), Curved s → ∀ n ≥ N, ∀ d, Data C s.x n d →
      (∀ i, 1/(18*sqrt n) ≤ gain s.a s.b s.c i) → Nonempty (Itinerary s C A n d)) :
    Supply C ((A:ℝ)+3*C+100000) N := by
  intro s h n hn d w floor
  obtain ⟨u⟩ := made s h n hn d w floor
  exact u.independent w.choice.big w.many

theorem from_itinerary (pos : 0 < C)
    (made : ∀ (s : Size), Curved s → ∀ n ≥ N, ∀ d, Data C s.x n d →
      (∀ i, 1/(18*sqrt n) ≤ gain s.a s.b s.c i) → Nonempty (Itinerary s C A n d)) :
    ∃ D : ℝ, ∀ (s : Size) (a b c : ℝ), [a,b,c].Perm [s.a,s.b,s.c] →
      ∃ P : Straight.MM (side a) (side b) (side c),
        P.Correct ∧ (P.work:ℝ) ≤ 2^(s.x+D*(1+s.err)) :=
  all_shapes (Nat.cast_pos.mpr pos) (by positivity) (supply_of_itinerary made)

end
end ThinMatmul.Aspect.Scale
