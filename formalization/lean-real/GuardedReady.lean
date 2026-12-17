import GuardedDebit

/-! Keep all three scale identities, the same catalog parameters and
one absolute degree for the depth lookup charges. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
namespace ThinMatmul.Cascade.Compile.Guarded
open Filter Real BudgetTransfer Grid ShortListScale
variable {δ ρ x H E S A C D : ℝ} {n n₁ n₂ J L q K W R : ℕ}

/-- This exposes the parameters needed to apply a uniform bound at
all three levels. Neither the catalog constant J nor the real factor A
depends on n. -/
theorem machines_absolute (hd : 0 < δ) (hh : δ ≤ 1/2) (hl : 184921 ≤ L) :
    ∃ J : ℕ, ∃ A C D : ℝ, 1 ≤ C ∧ A = catalogCost L J + 2 ∧
      ∀ᶠ n : ℕ in atTop,
      ∃ m : Machine, m.n = n ∧ m.mid = s n ∧ m.bot = s (s n) ∧
        m.L = L ∧ m.J = J ∧ m.table.cap + 2 = A ∧
        ∀ ρ x : ℝ, δ ≤ ρ → ρ ≤ 1-δ → 3*(n:ℝ)*Φ n ≤ x →
          let q := SharpBoundary.quotient L D n x
          (q:ℝ) ≤ x/n ∧ Ready m ρ x (factor (A+42) (Φ n)) (savingFactor n q) ((1+3*C)*q) := by
  obtain ⟨J,N,t⟩ := tables hd hh hl
  let A := catalogCost L J + 2
  have h : 6*(L:ℝ)+4 ≤ catalogCost L J := le_max_left _ _
  have ha : 1 ≤ A := by unfold A;linarith [Nat.cast_nonneg (α:=ℝ) L]
  obtain ⟨C,D,cp,_,ac,enough,g⟩ := levels hd hl ha
  have all : ∀ᶠ n : ℕ in atTop, Available δ A C D L n ∧ Nonempty (Strip δ n J L) := by
    filter_upwards [g,eventually_ge_atTop N] with n H hn
    obtain ⟨a⟩ := t n hn
    exact ⟨H,strip a⟩
  refine ⟨J,A,C,D,cp,rfl,?_⟩
  filter_upwards [all,grows.eventually all,grows.eventually (grows.eventually all)]
    with n h₁ h₂ h₃
  obtain ⟨p⟩ := h₁.2
  obtain ⟨u⟩ := h₂.2
  obtain ⟨v⟩ := h₃.2
  exact ⟨machine p u v (catalogCost L J) rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    fun _ _ lo hi big => ready p u v hd cp enough rfl ac h₁.1 h₂.1 h₃.1 lo hi big⟩

def Metered (m : Machine) (k : ℕ) (ρ x H S E : ℝ) : Prop :=
  ∀ K W R : ℕ, (K:ℝ) ≤ (2:ℝ)^(κ ρ*x-E) → vol x*H ≤ W → vol x*(1+H*S) ≤ R →
    let a := rows ρ x
    let b := cols ρ x
    ∃ p fee, paid m a b K W R = (some p,fee) ∧
      execute m a b K W R = some p ∧ fee ≤ (a*b+2)^k

theorem metered_ready :
    ∃ k : ℕ, ∀ {δ : ℝ} {L : ℕ}, 0 < δ → δ ≤ 1/2 → 184921 ≤ L →
    ∃ J : ℕ, ∃ A C D : ℝ, 1 ≤ C ∧ A = catalogCost L J + 2 ∧
      ∀ᶠ n : ℕ in atTop,
      ∃ m : Machine, m.n = n ∧ m.mid = s n ∧ m.bot = s (s n) ∧
        m.L = L ∧ m.J = J ∧ m.table.cap + 2 = A ∧
        ∀ ρ x : ℝ, δ ≤ ρ → ρ ≤ 1-δ → 3*(n:ℝ)*Φ n ≤ x →
          let q := SharpBoundary.quotient L D n x
          (q:ℝ) ≤ x/n ∧ Metered m k ρ x (factor (A+42) (Φ n)) (savingFactor n q) ((1+3*C)*q) := by
  obtain ⟨k,bill⟩ := uniform
  refine ⟨k,?_⟩
  intro δ L hd hh hl
  obtain ⟨J,A,C,D,cp,eq,large⟩ := machines_absolute hd hh hl
  refine ⟨J,A,C,D,cp,eq,?_⟩
  filter_upwards [large,eventually_ge_atTop 2] with n H hn
  obtain ⟨m,e₁,e₂,e₃,l,j,a,ready⟩ := H
  refine ⟨m,e₁,e₂,e₃,l,j,a,?_⟩
  intro ρ x lo hi big
  obtain ⟨high,h⟩ := ready ρ x lo hi big
  refine ⟨high,?_⟩
  intro K W R width work count
  obtain ⟨p,ok⟩ := h K W R width work count
  obtain ⟨same,cheap⟩ := bill m _ _ K W R (target_fit (ρ:=ρ) e₁ e₂ e₃ hn big)
  exact ⟨p,_,Prod.ext (same.trans ok) rfl,ok,cheap⟩

end ThinMatmul.Cascade.Compile.Guarded
