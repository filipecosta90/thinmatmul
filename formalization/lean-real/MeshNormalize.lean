import MeshAssemble
/-! Integer side lengths with controlled reciprocal weights. Adding
one after rounding up protects small gains. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5800
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Splits.Mesh
open PackedBranch (Shapes batches Job Dots)
open MultiState (rootX Leg)
open Population (ell r)
open SingleRun (loan)
open ThinMatmul.Shape (gain)
open ThinMatmul.Aspect.Scale
variable {n d C : ℕ} {s : Size}

open ThinMatmul.Shape (z rotate z_sum z_pos reciprocal_pos)
variable {a b c : ℝ}

noncomputable def weight (n : ℕ) (s : Size) (i : Leg) : ℕ := ⌈n*z s.a s.b s.c i⌉₊+1

theorem weight_bounds (p : 0 < s.c) (n : ℕ) (i : Leg) :
    n*z s.a s.b s.c i+1 ≤ (weight n s i:ℝ) ∧
    (weight n s i:ℝ) ≤ n*z s.a s.b s.c i+2 := by
  unfold weight
  push_cast
  have v := z_pos (p.trans_le (s.cb.trans s.ba)) (p.trans_le s.cb) p i
  exact ⟨add_le_add_left (Nat.le_ceil _) _,by
    linarith [Nat.ceil_lt_add_one (show 0≤n*z s.a s.b s.c i by positivity)]⟩

theorem weights (p : 0<s.c) (n : ℕ) :
    let w := weight n s
    0<w .y ∧ w .y ≤ w .z ∧ w .z ≤ w .x ∧ w .x ≤ n+2 ∧
    (n:ℝ) ≤ (w .x:ℝ)+w .y+w .z ∧ (w .x:ℝ)+w .y+w .z ≤ n+6 := by
  intro w
  have b := p.trans_le s.cb
  have a := b.trans_le s.ba
  have r := reciprocal_pos a b p
  have o : z s.a s.b s.c .y ≤ z s.a s.b s.c .z :=
    div_le_div_of_nonneg_right (one_div_le_one_div_of_le b s.ba) r.le
  have q : z s.a s.b s.c .z ≤ z s.a s.b s.c .x :=
    div_le_div_of_nonneg_right (one_div_le_one_div_of_le p s.cb) r.le
  have upper : z s.a s.b s.c .x ≤ 1 := by
    linarith [z_sum a b p,z_pos a b p .y,z_pos a b p .z]
  have m : (n:ℝ)*z s.a s.b s.c .x ≤ n := mul_le_of_le_one_right (by positivity) upper
  have f : w .x ≤ n+2 := by
    have e : ⌈(n:ℝ)*z s.a s.b s.c .x⌉₊ ≤ n := Nat.ceil_le.mpr m
    unfold w weight
    omega
  refine ⟨Nat.succ_pos _, Nat.succ_le_succ (Nat.ceil_mono (mul_le_mul_of_nonneg_left o
    (Nat.cast_nonneg n))),Nat.succ_le_succ (Nat.ceil_mono (mul_le_mul_of_nonneg_left q
    (Nat.cast_nonneg n))), f,?_⟩
  have e := congrArg (fun x : ℝ => (n:ℝ)*x) (z_sum a b p)
  unfold w
  constructor <;> linarith [weight_bounds p n .x, weight_bounds p n .y, weight_bounds p n .z]

theorem normalize {x y z₀ : ℕ} (hx : 0<x) (hy : 0<y) (hz : 0<z₀) (i : Leg) :
    z (↑(x*z₀:ℕ)) (↑(x*y:ℕ)) (↑(y*z₀:ℕ)) i =
      (match i with | .x => (x:ℝ) | .y => y | .z => z₀) / ((x:ℝ)+y+z₀) := by
  cases i <;> simp only [z,ThinMatmul.Shape.reciprocalSum,ThinMatmul.Shape.target] <;>
    push_cast <;> field_simp <;> ring

end ThinMatmul.Aspect.Splits.Mesh
