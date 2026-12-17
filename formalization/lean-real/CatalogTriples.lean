import CatalogAccess

/-! A fixed, finite table of unpowered seeds suffices for unbounded
powers and all aspects in a closed subinterval. -/
namespace ThinMatmul.Cascade.Compile
open Filter Real BudgetTransfer Grid ShortListScale
variable {δ ρ x H E S A C D : ℝ} {n n₁ n₂ J L q K W R : ℕ}

structure Machine where
  n : ℕ
  mid : ℕ
  bot : ℕ
  J : ℕ
  L : ℕ
  table : Menu n mid bot J L
  count : table.routines.length ≤ (n+1)*((mid+1)*(bot+1))

def Machine.execute (m : Machine) (a b K W R : ℕ) : Option (Answer a b 3 K W R) :=
  scan a b K W R m.table.routines

def Machine.Ready (m : Machine) (ρ x H S E : ℝ) : Prop :=
  ∀ K W R : ℕ, (K:ℝ) ≤ (2:ℝ)^(κ ρ*x-E) → vol x*H ≤ W → vol x*(1+H*S) ≤ R →
    ∃ p, m.execute (rows ρ x) (cols ρ x) K W R = some p

def machine (p : Strip δ n J L) (u : Strip δ n₁ J L) (v : Strip δ n₂ J L)
    (price : ℝ) (ok : price = catalogCost L J) : Machine :=
  ⟨n,n₁,n₂,J,L,useStrips p u v price ok,by
    rw [Menu.count]
    exact Nat.mul_le_mul p.short (Nat.mul_le_mul u.short v.short)⟩

theorem ready (p : Strip δ n J L) (u : Strip δ (s n) J L) (v : Strip δ (s (s n)) J L)
    (hd : 0 < δ) (cp : 1 ≤ C) (enough : 2 ≤ δ*C)
    (eq : A = catalogCost L J + 2) (ac : A+42 ≤ C)
    (h₁ : Available δ A C D L n) (h₂ : Available δ A C D L (s n))
    (h₃ : Available δ A C D L (s (s n))) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ)
    (big : 3*(n:ℝ)*Φ n ≤ x) :
    let q := SharpBoundary.quotient L D n x
    (q:ℝ) ≤ x/n ∧ (machine p u v (catalogCost L J) rfl).Ready ρ x
      (factor (A+42) (Φ n)) (savingFactor n q) ((1+3*C)*q) := by
  subst A
  obtain ⟨a,b,c,mem⟩ := covers p u v hd lo hi
  obtain ⟨_,_,high,g⟩ := h₁.2 ρ x lo hi big
  obtain ⟨y,f⟩ := g a
  obtain ⟨z,h⟩ := (h₂.2 ρ y lo hi f.1.room).2.2.2 b
  obtain ⟨w,i⟩ := (h₃.2 ρ z lo hi h.1.room).2.2.2 c
  have successful := three a b c f h i hd lo hi ac cp enough h₃.1
  exact ⟨high,fun _ _ _ width work products =>
    scan_ok _ _ mem (successful.choose width work products)⟩

theorem machines (hd : 0 < δ) (hh : δ ≤ 1/2) (hl : 184921 ≤ L) :
    ∃ A C D : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ m : Machine, m.n = n ∧ ∀ ρ x : ℝ, δ ≤ ρ → ρ ≤ 1-δ → 3*(n:ℝ)*Φ n ≤ x →
        let q := SharpBoundary.quotient L D n x
        (q:ℝ) ≤ x/n ∧ m.Ready ρ x (factor (A+42) (Φ n)) (savingFactor n q) ((1+3*C)*q) := by
  obtain ⟨J,N,t⟩ := tables hd hh hl
  let A := catalogCost L J + 2
  have h : 6*(L:ℝ)+4 ≤ catalogCost L J := le_max_left _ _
  have ha : 1 ≤ A := by unfold A;linarith [Nat.cast_nonneg (α:=ℝ) L]
  obtain ⟨C,D,cp,_,ac,enough,g⟩ := levels hd hl ha
  have all : ∀ᶠ n : ℕ in atTop, Available δ A C D L n ∧ Nonempty (Strip δ n J L) := by
    filter_upwards [g,eventually_ge_atTop N] with n H hn
    obtain ⟨a⟩ := t n hn
    exact ⟨H,strip a⟩
  refine ⟨A,C,D,cp,?_⟩
  filter_upwards [all,grows.eventually all,grows.eventually (grows.eventually all)]
    with n h₁ h₂ h₃
  obtain ⟨p⟩ := h₁.2
  obtain ⟨u⟩ := h₂.2
  obtain ⟨v⟩ := h₃.2
  exact ⟨_,rfl,fun _ _ lo hi big => ready p u v hd cp enough rfl ac h₁.1 h₂.1 h₃.1 lo hi big⟩

end ThinMatmul.Cascade.Compile
