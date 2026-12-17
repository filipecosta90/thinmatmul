import PowerTotal
import GuardedReady

/-! The degree is fixed before the gap parameter n. The charges
include the gate and archive costs of rejected candidates as well as
the metered lookups in the search which returned the answer. -/
namespace ThinMatmul.Cascade.Compile.Guarded
open ShortListScale BudgetTransfer Filter
variable {δ : ℝ} {L : ℕ}

def Priced (m : Machine) (k : ℕ) (ρ x H S E : ℝ) : Prop :=
  ∀ K W R : ℕ, (K:ℝ) ≤ (2:ℝ)^(κ ρ*x-E) → vol x*H ≤ W → vol x*(1+H*S) ≤ R →
    let a := rows ρ x
    let b := cols ρ x
    ∃ p fee, paid m a b K W R = (some p,fee) ∧
      execute m a b K W R = some p ∧ fee + measuredWork m.table a b ≤ (a*b+2)^k

theorem uniform_work (hd : 0 < δ) (hh : δ ≤ 1/2) (hl : 184921 ≤ L) :
    ∃ k J : ℕ, ∃ A C D : ℝ, 1 ≤ C ∧ A = catalogCost L J + 2 ∧
      ∀ᶠ n : ℕ in atTop, ∃ m : Machine, m.n = n ∧ m.L = L ∧ m.J = J ∧
        ∀ ρ x : ℝ, δ ≤ ρ → ρ ≤ 1-δ → 3*(n:ℝ)*Φ n ≤ x →
          let q := SharpBoundary.quotient L D n x
          (q:ℝ) ≤ x/n ∧ Priced m k ρ x (factor (A+42) (Φ n)) (savingFactor n q) ((1+3*C)*q) := by
  obtain ⟨k,price⟩ := metered_ready
  obtain ⟨J,A,C,D,cp,eq,large⟩ := price hd hh hl
  obtain ⟨r,work⟩ := uniform_area L J
  have z := Poly.linear.add (Poly.constant 2)
  obtain ⟨w,pay⟩ := (z.power k).add (z.power r)
  refine ⟨w,J,A,C,D,cp,eq,?_⟩
  filter_upwards [large,eventually_ge_atTop 2] with n H hn
  obtain ⟨m,e₁,e₂,e₃,l,j,_,ready⟩ := H
  refine ⟨m,e₁,l,j,?_⟩
  intro ρ x lo hi big
  obtain ⟨high,h⟩ := ready ρ x lo hi big
  obtain ⟨a,b,c⟩ := target_fit (ρ:=ρ) e₁ e₂ e₃ hn big
  have e := work m (rows ρ x) (cols ρ x) l j (side_pos ..) (side_pos ..) a b c
  refine ⟨high,?_⟩
  intro K W R width budget count
  obtain ⟨p,fee,ok,out,f⟩ := h K W R width budget count
  exact ⟨p,fee,ok,out,(Nat.add_le_add f e).trans (pay (rows ρ x * cols ρ x))⟩

end ThinMatmul.Cascade.Compile.Guarded
