import BoundaryTail
/-! The recursive mean is the expectation for the same finite histories
used in the second moment calculation. -/
set_option autoImplicit false
namespace ThinMatmul.Border.Tail
noncomputable section

theorem expectation (f : ℝ) (i : Mark) (l : List Move) (z : Mark) :
    run f l (score i l z) = mean f i l z := by
  induction l generalizing z with
  | nil => rfl
  | cons a l ih =>
    have value (b : Bool) :
        run f l (fun w => score i (a::l) z (b::w)) =
          a.credit i z + mean f i l (if b then a.aim else z) := by
      simp only [score]
      rw [plus f l (fun _ => a.credit i z) (score i l (if b then a.aim else z)),
        constant,ih]
    simp only [run,mean,value,Bool.false_eq_true,ite_false,ite_true]
    ring

theorem Chosen.centered {n : ℕ} {f ρ : ℝ} {a : Jobs}
    (z : Chosen n ρ a) (hn : 2 ≤ n) (hf : Range f) (i : Mark) :
    let μ := run f (moves a) (score i (moves a) none)
    run f (moves a) (fun w => (score i (moves a) none w - μ)^2) ≤ 128*n := by
  dsimp only
  obtain ⟨valid,cost⟩ := z.bounds hn hf
  rw [expectation]
  have h := variance (f:=f) (l:=moves a) (fun _ v => (valid _ v).1)
    i none (mean f i (moves a) none)
  rw [sub_self] at h
  linarith only [h,cost]

end
end ThinMatmul.Border.Tail
