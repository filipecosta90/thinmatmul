import ExactSource

/-! The fixed-gap clock takes its witness from the generated tables.
The same compact catalog works at every input size. -/
namespace ThinMatmul.Cascade.Compile.Guarded
open Filter ShortListScale BudgetTransfer
variable {L : ℕ} {δ : ℝ}

theorem uniform_search (hd : 0 < δ) (hh : δ ≤ 1/2) (hl : 184921 ≤ L) :
    ∃ k F : ℕ, ∃ A C D : ℝ, 1 ≤ C ∧
      ∀ᶠ n : ℕ in atTop, ∃ M : Machine, ∃ guard : Allows M.L M.J F,
        ∃ x₀ : Origin M F, M.n = n ∧
        (∀ N, (share M N).count ≤ 6*(8*N).log2) ∧
        ∀ ρ x : ℝ, δ ≤ ρ → ρ ≤ 1-δ → 3*(n:ℝ)*Φ n ≤ x →
          let q := SharpBoundary.quotient L D n x
          (q:ℝ) ≤ x/n ∧ Issued M guard x₀ k ρ x (factor (A+42) (Φ n)) (savingFactor n q) ((1+3*C)*q) := by
  obtain ⟨t,near⟩ := exists_nat_gt (1/δ)
  have two : 2 ≤ t := by
    have : (2:ℝ) ≤ t := ((le_div_iff₀ hd).mpr (by linarith : (2:ℝ)*δ ≤ 1)).trans near.le
    exact_mod_cast this
  have fit : 1/(t:ℝ) ≤ δ := by
    have tp : (0:ℝ) < t := (by positivity : (0:ℝ) < 1/δ).trans near
    rw [div_le_iff₀ tp,mul_comm]
    exact (div_le_iff₀ hd).mp near.le
  obtain ⟨k,F,A,C,D,cp,_,large⟩ := generated_clock two hl
  refine ⟨k,F,A,C,D,cp,?_⟩
  filter_upwards [large] with n h
  obtain ⟨c,ready⟩ := h
  have short : Short c.clock :=
    ⟨c.top.list_size c.large,c.mid.list_size c.large,c.bot.list_size c.large⟩
  refine ⟨c.clock,c.degree,⟨n,t,L,c,rfl⟩,rfl,fun N => shared_count c.clock N short,?_⟩
  intro ρ x lo hi big
  obtain ⟨high,ok⟩ := ready ρ x (fit.trans lo) (by linarith) big
  refine ⟨high,?_⟩
  intro K W R width budget count
  exact ok K W R width budget count

end ThinMatmul.Cascade.Compile.Guarded

