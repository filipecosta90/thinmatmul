import ThinMatmul.FiniteFormula
import ThinMatmul.PanelWork

/-!
The reduction in Theorem 1.1 from the
scalar finite formula of the earlier finite formula lemma. Explicit programs, one positive
integer exponent denominator and field-independent constants. All
power comparisons are over the natural numbers.
-/
namespace ThinMatmul.FixedExponent
open Lean.Grind ThinMatmul.FiniteFormula ThinMatmul.Scaling ThinMatmul.FixedWidth
universe u
variable {N m p q z B : Nat} {K : Type u} [CommRing K]

def t := 262144
def budget := 100000000000

theorem panels : Panels .work K t budget := by
  intro n v pos size
  unfold t at size
  obtain ⟨P,h,impl⟩ := Panel.thin_work (v := v) (a := n) (b := n) size size pos
  obtain ⟨F,ok,cost,eq⟩ := impl (K := K)
  refine ⟨.shared P F ok,?_,?_,?_⟩
  · intro X Y i j
    change F.eval X Y i j = _
    rw [eq]; exact P.correct K _ _ _ _
  · rw [Nat.mul_assoc] at cost
    exact cost
  · exact Nat.le_trans h (Nat.mul_le_mul_left (n*n) (Nat.add_le_add_left (by decide : 15 ≤ budget) v))

theorem cofinal (pos : 0 < N) (beta : 2*p < q) (width : m^q ≤ N^p) :
    m^(2*(4*p+2)) ≤ N^(4*p) := by
  apply (Nat.pow_le_pow_iff_left (by omega : q ≠ 0)).mp
  rw [← Nat.pow_mul, Nat.mul_comm _ q, Nat.pow_mul, ← Nat.pow_mul N]
  apply Nat.le_trans (Nat.pow_le_pow_left width _)
  rw [← Nat.pow_mul]
  apply Nat.pow_le_pow_right pos
  have := Nat.mul_le_mul_left (4*p) beta
  grind

/-- Specializing to z/(2(z+2)), with polynomial saving N^(-1/E)
encoded by N ≤ r^E. The program supplies both cost bounds. -/
theorem fixed (finite : ExistsFormula K B (denominator t z))
    (pos : 0 < N) (width : m^(2*(z+2)) ≤ N^z) :
    0 < saving B t z ∧
    ∃ (C : Certificate .work K N m t z) (r : Nat),
      C.Correct ∧ 0 < r ∧ N ≤ r^saving B t z ∧
      C.products*r ≤ N*N*(r + rankCap B t z budget) ∧
      C.work ≤ workCap B t z (overhead B) budget * (N*N) :=
  reduction (by decide) finite panels pos width

/-- Field-uniform seed supplied by FixedConstruction. Only reciprocal
integer values of η are needed. -/
def Lemma31 : Prop :=
  ∀ h : Nat, 2 < h → ∃ B : Nat, 2 ≤ B ∧
    ∀ (K : Type u) [Field K], ExistsFormula K B h

/-- All rational exponents below 1/2, uniformly over fields. The
integer E represents λ=1/E. The exponent and both constants are
chosen before the field, dimensions or inputs. -/
theorem fixed_exponent (finite : Lemma31.{u}) (beta : 2*p < q) :
    ∃ E W R : Nat, 0 < E ∧
    ∀ (K : Type u) [Field K] (N m : Nat), 0 < N → m^q ≤ N^p →
    ∃ (C : Certificate .work K N m t (4*p)) (r : Nat),
      C.Correct ∧ 0 < r ∧ N ≤ r^E ∧
      C.products*r ≤ N*N*(r + R) ∧ C.work ≤ W*(N*N) := by
  have ht : 0 < t := by decide
  have hs : 0 < step t (4*p) := step_pos ht
  have hd : 2 < denominator t (4*p) := by unfold denominator; omega
  obtain ⟨b,hb,h⟩ := finite _ hd
  refine ⟨saving b t (4*p),workCap b t (4*p) (overhead b) budget,
    rankCap b t (4*p) budget, Nat.mul_pos (by omega) hs, ?_⟩
  intro L _ n w hn hw
  exact (fixed (h L) hn (cofinal hn beta hw)).2

end ThinMatmul.FixedExponent
