import MeshNormalize
import MeshPerturb

/-! Every positive real aspect with the required gain floor can be
covered by one of the integer triples in a box of side (n+2)^2. -/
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

open ThinMatmul.Shape (z z_pos z_sum rotate)

theorem approximate (p : 0 < s.c) (hn : 513 ≤ n)
    (bound : ∀ i, 1/(18*√(n:ℝ)) ≤ gain s.a s.b s.c i) :
    ∃ a b c : ℕ, 0<c ∧ c≤b ∧ b≤a ∧ a≤(n+2)^2 ∧
      (∀ i, 1/(18*√(n:ℝ)) ≤ gain a b c i) ∧
      ∀ i, |gain a b c i - gain s.a s.b s.c i| ≤ 128/n := by
  let w := weight n s
  let D := (w .x:ℝ)+w .y+w .z
  obtain ⟨hy,yz,zx,top,lo,hi⟩ := weights p n
  have hz := hy.trans_le yz
  have hx := hz.trans_le zx
  let a := w .x*w .z
  let b := w .x*w .y
  let c := w .y*w .z
  have eq (i : Leg) : z a b c i = (w i:ℝ) / D := by
    rw [show z a b c i = _ from normalize hx hy hz i]
    cases i <;> rfl
  have b₀ := p.trans_le s.cb
  have a₀ := b₀.trans_le s.ba
  have pair (i : Leg) :
      1/(18*√(n:ℝ)) ≤ gain a b c i ∧ |gain a b c i - gain s.a s.b s.c i| ≤ 128/n := by
    have sum : z s.a s.b s.c (rotate i) + z s.a s.b s.c (rotate (rotate i)) ≤ 1 := by
      have pos := z_pos a₀ b₀ p i
      cases i <;> simp only [rotate] <;> linarith [z_sum a₀ b₀ p]
    unfold gain
    rw [eq,eq]
    exact perturb (z_pos a₀ b₀ p _).le (z_pos a₀ b₀ p _).le sum hn
      (weight_bounds p n _).1 (weight_bounds p n _).2
      (weight_bounds p n _).1 (weight_bounds p n _).2 lo hi (bound i)
  refine ⟨a,b,c,Nat.mul_pos hy hz,?_,Nat.mul_le_mul_left _ yz,?_,
    fun i => (pair i).1,fun i => (pair i).2⟩
  · unfold b c
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ zx
  · rw [sq]
    exact Nat.mul_le_mul top (zx.trans top)

end ThinMatmul.Aspect.Splits.Mesh
