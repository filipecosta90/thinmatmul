import IntegerChoiceBits

/-! Actual integral shape lengths give a common denominator of degree
two for the three probabilities. -/
set_option autoImplicit false
namespace ThinMatmul.IntegerChoice
open MultiState (Leg)
open Aspect.Splits (axes pairs)
open Population (ell r)
open ThinMatmul.Dyadic (level schedule)
variable {a b c n d : ℕ}

def areaSum (a b c : ℕ) := a*b + b*c + c*a

def opposite (a b c : ℕ) : Leg → ℕ
  | .x => a*b
  | .y => b*c
  | .z => c*a

def script (a b c n : ℕ) :=
  (run [.x,.y,.z] .x (areaSum a b c) (opposite a b c) (schedule (level n) n)).pick

theorem shape (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Law axes (areaSum a b c) (opposite a b c) (Shape.z a b c) := by
  have pa : 0 < (a:ℝ) := by positivity
  have pb : 0 < (b:ℝ) := by positivity
  have pc : 0 < (c:ℝ) := by positivity
  refine ⟨by unfold areaSum; positivity,?_,Shape.z_law pa pb pc⟩
  intro i
  cases i <;> simp only [areaSum,opposite,Shape.z,Shape.target,Shape.reciprocalSum] <;>
    push_cast <;> field_simp <;> ring

theorem curved (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn : 2 ≤ n) :
    Aspect.Splits.Balanced (Shape.z a b c) (script a b c n) (pairs n) :=
  (whole (shape ha hb hc) .x hn).2.2

theorem curved_bits (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : 2 ≤ n) (hd : n*r n*ell n ≤ d)
    {l u} (e : l++u = pairs n) (i : Leg) :
    ((run axes .x (areaSum a b c) (opposite a b c) u).num i).natAbs ≤
      2*areaSum a b c*2^(3*d) := by
  obtain ⟨a,b⟩ := stage (shape ha hb hc) .x hn hd e
  exact (b i).trans (Nat.mul_le_mul_left _ a)

end ThinMatmul.IntegerChoice
