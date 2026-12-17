import RefreshDuration
import RefreshWords
import GroupRefreshOccupation
import GroupRefreshUnion

/-! Project each time interval to its last successful mark, or
to none if it did not refresh the output. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Refresh
open Real
noncomputable section
variable {m n k a b c i j : ℕ} {p q x y z : ℝ}
variable {s t w : List (Fin 3)} {l r : List ℕ}
variable {Z : Fin 3 → ℝ} {o : Fin 3} {ts us : List ℝ} {w₀ : Path}

abbrev Flag := Option (Fin 3)

def lastFlag : Path → Flag
  | [] => none
  | (i,b)::w => (lastFlag w).or (if b then some i else none)

def average (Z : Fin 3 → ℝ) (F : Flag → ℝ) := ∑ i, Z i * F (some i)

theorem eval_flag (hz : Valid Z) (ht : Ready ts) (F : Flag → ℝ) :
    expect Z ts (fun w => F (lastFlag w)) =
    exp (-spanTime ts)*F none+(1-exp (-spanTime ts))*average Z F := by
  induction ts generalizing F with
  | nil => simp [expect,spanTime,lastFlag]
  | cons t ts ih =>
    rw [expect_cons,silent_prob ht]
    simp only [lastFlag,Bool.false_eq_true,ite_false,ite_true]
    have v (x : Flag) :
        expect Z ts (fun w => F ((lastFlag w).or x)) =
          exp (-spanTime ts)*F x+(1-exp (-spanTime ts))*average Z F :=
      ih ht.tail (fun y => F (y.or x))
    simp only [v]
    let a := exp (-spanTime ts)
    let u := (1-t)*(a*F none+(1-a)*average Z F)+t*((1-a)*average Z F)
    calc
      _ = ∑ i, (Z i*u+t*a*(Z i*F (some i))) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold u a
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hz.2]
        unfold u a average
        ring

theorem last_flag (o : Fin 3) (w : Path) : lastMark o w = (lastFlag w).getD o := by
  induction w generalizing o with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    rw [lastMark,lastFlag,ih]
    cases lastFlag w <;> cases b <;> rfl

end
end ThinMatmul.Border.Refresh
