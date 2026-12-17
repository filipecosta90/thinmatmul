import GuardedPageShared

/-! Keep all three scale identities, the same catalog parameters and
the cardinality certificate for the shared lists. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
namespace ThinMatmul.Cascade.Compile.Guarded
open Filter Real BudgetTransfer Grid ShortListScale
variable {δ ρ x H E S A C D : ℝ} {n n₁ n₂ J L q K W R : ℕ}

/-- This exposes the parameters needed to apply a uniform bound at
all three levels. Neither the catalog constant J nor the real factor A
depends on n. -/
theorem machines_short (hd : 0 < δ) (hh : δ ≤ 1/2) (hl : 184921 ≤ L) :
    ∃ J : ℕ, ∃ A C D : ℝ, 1 ≤ C ∧ A = catalogCost L J + 2 ∧
      ∀ᶠ n : ℕ in atTop,
      ∃ m : Machine, Short m ∧ m.n = n ∧ m.mid = s n ∧ m.bot = s (s n) ∧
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
  exact ⟨machine p u v (catalogCost L J) rfl,machine_short p u v _ rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    fun _ _ lo hi big => ready p u v hd cp enough rfl ac h₁.1 h₂.1 h₃.1 lo hi big⟩

/-- Before choosing any aspect or checking any budget, there is one
finite input for each area. It works for every shape of that area. -/
theorem shared_ready (hd : 0 < δ) (hh : δ ≤ 1/2) (hl : 184921 ≤ L) :
    ∃ J : ℕ, ∃ A C D : ℝ, 1 ≤ C ∧ A = catalogCost L J + 2 ∧
      ∀ᶠ n : ℕ in atTop,
      ∃ src : (N : ℕ) → Shared n (s n) (s (s n)) N J L,
        (∀ N, (src N).count ≤ 6*(8*N).log2) ∧
        ∀ ρ x : ℝ, δ ≤ ρ → ρ ≤ 1-δ → 3*(n:ℝ)*Φ n ≤ x →
          let q := SharpBoundary.quotient L D n x
          let H := factor (A+42) (Φ n)
          let a := rows ρ x
          let b := cols ρ x
          (q:ℝ) ≤ x/n ∧ ∀ K W R : ℕ, (K:ℝ) ≤ (2:ℝ)^(κ ρ*x-(1+3*C)*q) →
            vol x*H ≤ W → vol x*(1+H*savingFactor n q) ≤ R →
            ∃ p, (src (a*b)).run a b K W R = some p := by
  obtain ⟨J,A,C,D,cp,eq,enough⟩ := machines_short hd hh hl
  refine ⟨J,A,C,D,cp,eq,?_⟩
  filter_upwards [enough] with n h
  obtain ⟨m,short,h₁,h₂,h₃,l,j,_,good⟩ := h
  subst n J L
  have body : ∃ src : (N : ℕ) → Shared m.n (s m.n) (s (s m.n)) N m.J m.L,
      (∀ N, (src N).count ≤ 6*(8*N).log2) ∧
      ∀ a b K W R, (src (a*b)).run a b K W R = execute m a b K W R := by
    rw [← h₃,← h₂]
    exact ⟨share m,fun N => shared_count m N short,shared_run m⟩
  obtain ⟨src,size,same⟩ := body
  refine ⟨src,size,?_⟩
  intro ρ x lo hi large
  obtain ⟨high,run⟩ := good ρ x lo hi large
  refine ⟨high,?_⟩
  intro K W R width work products
  rw [same]
  exact run K W R width work products

end ThinMatmul.Cascade.Compile.Guarded
