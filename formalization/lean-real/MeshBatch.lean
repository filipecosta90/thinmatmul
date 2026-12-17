import StraightPack

/-! Arithmetic interface to the three compact-family scales.
The actual itinerary may use a rounded aspect. Its counts are compared
directly with the requested aspect and it must meet the generator filter. -/
set_option autoImplicit false
namespace ThinMatmul.Aspect.Mesh
open Scale Shape
open Real (sqrt)

abbrev Filtered (C : ℕ) := ∀ {n d : ℕ} {z : Size} {B : ℕ}, Itinerary z C B n d → Prop

structure Batch (s : Size) (C : ℕ) (A : ℝ) (n d : ℕ) (admissible : Filtered C) where
  z : Size
  B : ℕ
  u : Itinerary z C B n d
  accepted : admissible u
  issued : (2:ℝ)^(outer C n d - A*d) ≤ u.num
  low : ∀ i, (2:ℝ)^(2*n*d*gain s.a s.b s.c i-A*d) ≤ u.width i
  high : ∀ i, (u.width i:ℝ) ≤ 2^(2*n*d*gain s.a s.b s.c i+A*d)

def Supply (C : ℕ) (A : ℝ) (N : ℕ) (admissible : Filtered C) :=
  ∀ s : Size, Curved s → ∀ n ≥ N, ∀ d, Data C s.x n d →
    (∀ i, 1/(18*sqrt n) ≤ gain s.a s.b s.c i) →
    Nonempty (Batch s C A n d admissible)

variable {s : Size} {C B n d : ℕ} {A : ℝ} {admissible : Filtered C}

def accept (u : Itinerary s C B n d) (ok : admissible u) (size : (B:ℝ) ≤ A) :
    Batch s C A n d admissible :=
  have p := mul_le_mul_of_nonneg_right size (Nat.cast_nonneg (α:=ℝ) d)
  ⟨s,B,u,ok,(exp_mono (sub_le_sub_left p _)).trans u.issued,
    fun i => (exp_mono (sub_le_sub_left p _)).trans (u.low i),
    fun i => (u.high i).trans (exp_mono (add_le_add_right p _))⟩

end ThinMatmul.Aspect.Mesh
