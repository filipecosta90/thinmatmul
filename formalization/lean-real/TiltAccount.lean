import TiltApply
import TiltMeter

/-! An exponent independent of the tilt, aspect, and input lengths.
Use the recorded cost of the reader that produces the selected program. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real Filter
variable {A C D ρ δ x y z H S E w : ℝ} {M n u v L B m d r t a b K : ℕ}

variable {k : ℕ}

def UniformCost (f : Engine t L → ℕ → ℕ → ℕ → ℕ) :=
  ∃ k, ∀ g, Affordable (f g) k

theorem UniformCost.sum {f z : Engine t L → ℕ → ℕ → ℕ → ℕ} (x : UniformCost f) (y : UniformCost z) :
    UniformCost (fun g a b K => f g a b K + z g a b K) := by
  obtain ⟨j,p⟩ := x
  obtain ⟨k,q⟩ := y
  obtain ⟨l,r⟩ := ((Poly.linear.add (Poly.constant 2)).power j).add
    ((Poly.linear.add (Poly.constant 2)).power k)
  exact ⟨l,fun g a b K ha hb hk => (Nat.add_le_add (p g a b K ha hb hk) (q g a b K ha hb hk)).trans
    (r (a*b+K))⟩

theorem Joint.paid {f : Charge t L} (h : Joint f) :
    UniformCost (fun g a b _ => total f g a b) := by
  obtain ⟨k,b⟩ := h
  exact ⟨k,fun g a c _ ha hc _ => (b g a c ha hc).trans
    (Nat.pow_le_pow_left (by omega) _)⟩

def completion (g : Engine t L) (a b K : ℕ) :=
  1 + 2*(a*K*b) + (g.build a b K).P.work + (g.face a b K).P.work

theorem completion_paid : UniformCost (completion (t:=t) (L:=L)) := by
  have d := (Poly.constant 2).mul (Poly.linear.mul Poly.linear)
  obtain ⟨k,p⟩ := (((Poly.constant 1).add d).add d).add ((Poly.constant 3).mul d)
  refine ⟨k,?_⟩
  intro g a b K ha hb hk
  have m : 2*(a*K*b) ≤ 2*((a*b+K)*(a*b+K)) := by
    rw [mul_right_comm a]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_add_right ..) (Nat.le_add_left ..))
  have w := (g.direct a b K).trans m
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left m 1) w)
    ((g.face_le a b K hb).trans (Nat.mul_le_mul_left _ w))).trans (p (a*b+K))

noncomputable def Engine.fee (g : Engine t L) (deg : CoversSeeds L B)
    (extra : Charge t L) (a b K : ℕ) :=
  (g.seedBuild deg a b K).2 + total (source deg) g a b +
    total instructions g a b + total extra g a b + completion g a b K

theorem pay (deg : Stations.Covers L B) (extra : Charge t L) (h : Joint extra) :
    UniformCost (fun g : Engine t L => g.fee (fun _ => Stations.ordinary_degree deg) extra) := by
  let d : CoversSeeds L B := fun _ => Stations.ordinary_degree deg
  have init : UniformCost (fun g : Engine t L => fun a b K => (g.seedBuild d a b K).2) := by
    simp only [Engine.seedBuild_eq]
    exact (seed_joint d).paid
  exact (((init.sum (source_joint d).paid).sum (instructions_joint deg).paid).sum
    h.paid).sum completion_paid

end ThinMatmul.Cascade.Compile.Guarded.First
