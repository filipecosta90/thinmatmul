import BorderDebit
import BorderModel

/-! Sum the per-key losses using a test pulled back through the
actual successor map. This is the dual form of summing the positive
deficits and allows arbitrary deletions, including an unfunded state. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace ThinMatmul.Border
variable {I J : Type} {s : ℕ}

def Stack.paid (U : Stack I) (test : I → ℝ) :=
  totalWeight U.keys (fun i => (U.count i:ℝ)*test i)

namespace Group
variable [DecidableEq J] [Fintype J] (g : Group s I J)

def back (test : J → ℝ) (i : I) :=
  totalWeight (g.paths i) (fun w => (g.series i).prob w * test (g.key (i,w)))

omit [DecidableEq J] [Fintype J] in
theorem bounded {test : J → ℝ} (bound : ∀ j, test j ≤ 1) (i : I) :
    g.back test i ≤ 1 :=
  (totalWeight.mono _ fun w _ =>
    mul_le_of_le_one_right ((g.series i).positive_probability w) (bound _)).trans
    ((g.series i).mass_le (g.keep i))

theorem payable (U : Stack I) (W : J → Box) (P : ℕ)
    (each : ∀ i ∈ U.keys, ∀ w ∈ g.paths i,
      gamma*((U.count i:ℝ)-P)*(g.series i).prob w ≤ g.number U (i,w))
    (test : J → ℝ) (pos : ∀ j, 0 ≤ test j) (bound : ∀ j, test j ≤ 1) :
    gamma*U.paid (g.back test) ≤ (g.reached U W).paid test + U.keys.length*(P:ℝ) := by
  let p : I → ℝ := fun i => gamma*((U.count i:ℝ)-P)
  have funds (j : J) : g.send U p j ≤ (g.total U j:ℝ) := by
    have cap := g.lower U (p:=p) (q:=fun _ => 1) j
    rw [mul_one] at cap
    apply cap
    rintro ⟨i,w⟩ e _
    obtain ⟨hi,hw⟩ := (g.edge U _ _).mp e
    rw [mul_one]
    exact each i hi w hw
  have pool : totalWeight U.keys (fun i => p i*g.back test i) ≤ (g.reached U W).paid test := by
    rw [show totalWeight U.keys (fun i => p i*g.back test i) = _
      from (g.weighted U W p test).symm]
    exact totalWeight.mono _ fun j _ => mul_le_mul_of_nonneg_right (funds j) (pos j)
  refine le_trans ?_ (add_le_add pool le_rfl)
  rw [Stack.paid,← totalWeight.factor,← totalWeight.constant,← totalWeight.plus]
  refine totalWeight.mono _ ?_
  intro i _
  have a := (mul_le_mul_of_nonneg_left (g.bounded bound i) gamma_range.1.le).trans
    (by simpa using gamma_range.2)
  unfold p
  linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) P)]

end Group
end ThinMatmul.Border
