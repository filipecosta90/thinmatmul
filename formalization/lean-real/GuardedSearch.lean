import GuardedLevels

/-! Compute the filtered trial list once, before running the station
routines. The original width, work and product tests are unchanged. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000
namespace ThinMatmul.Cascade.Compile.Guarded
open Filter Real BudgetTransfer Grid ShortListScale
variable {δ ρ x H E S A C D : ℝ} {n n₁ n₂ J L q K W R d a b : ℕ}

theorem Done.choose {t : Book L ρ A d} (h : Done t x H S E)
    (width : (K:ℝ) ≤ (2:ℝ)^(κ ρ*x-E)) (work : vol x*H ≤ W)
    (products : vol x*(1+H*S) ≤ R) :
    ∃ p, t.search (rows ρ x) (cols ρ x) K W R (trials (profile t) (rows ρ x * cols ρ x)) = some p := by
  obtain ⟨xs,mem,p,ok,c,w⟩ := h _ le_rfl
  have hp := p.pos
  have k := width.trans ((le_logb_iff_rpow_le (by norm_num) (by positivity)).mp w)
  exact t.find p xs ok ⟨Nat.cast_le.mp k,Nat.cast_le.mp (c.work.trans work),
    Nat.cast_le.mp (c.products.trans products)⟩ _ mem

def scan (l : List (List Entry)) (a b K W R : ℕ) : List (Runtime 3) → Option (Answer a b 3 K W R)
  | [] => none
  | f::fs =>
    match search f a b K W R l with
    | some p => some p
    | none => scan l a b K W R fs

theorem scan_ok (l : List (List Entry)) (fs : List (Runtime 3)) (t : Book L ρ A 3)
    (mem : t.run ∈ fs) (hit : ∃ p, t.search a b K W R l = some p) :
    ∃ u, scan l a b K W R fs = some u := by
  induction fs with
  | nil => simp at mem
  | cons f fs ih =>
    rw [scan]
    rcases List.mem_cons.mp mem with rfl|h
    · obtain ⟨p,e⟩ := hit
      rw [search_eq,e]
      exact ⟨_,rfl⟩
    · split
      · exact ⟨_,rfl⟩
      · exact ih h

def execute (m : Machine) (a b K W R : ℕ) : Option (Answer a b 3 K W R) :=
  scan (trials [m.n,m.mid,m.bot] (a*b)) a b K W R m.table.routines

def Ready (m : Machine) (ρ x H S E : ℝ) : Prop :=
  ∀ K W R : ℕ, (K:ℝ) ≤ (2:ℝ)^(κ ρ*x-E) → vol x*H ≤ W → vol x*(1+H*S) ≤ R →
    ∃ p, execute m (rows ρ x) (cols ρ x) K W R = some p

theorem ready (p : Strip δ n J L) (u : Strip δ (s n) J L) (v : Strip δ (s (s n)) J L)
    (hd : 0 < δ) (cp : 1 ≤ C) (enough : 2 ≤ δ*C)
    (eq : A = catalogCost L J + 2) (ac : A+42 ≤ C)
    (h₁ : Available δ A C D L n) (h₂ : Available δ A C D L (s n))
    (h₃ : Available δ A C D L (s (s n))) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ)
    (big : 3*(n:ℝ)*Φ n ≤ x) :
    let q := SharpBoundary.quotient L D n x
    (q:ℝ) ≤ x/n ∧ Ready (machine p u v (catalogCost L J) rfl) ρ x
      (factor (A+42) (Φ n)) (savingFactor n q) ((1+3*C)*q) := by
  subst A
  obtain ⟨a,b,c,mem⟩ := covers p u v hd lo hi
  obtain ⟨_,_,high,g⟩ := h₁.2 ρ x lo hi big
  obtain ⟨y,f⟩ := g a
  obtain ⟨z,h⟩ := (h₂.2 ρ y lo hi f.1.room).2.2.2 b
  obtain ⟨w,i⟩ := (h₃.2 ρ z lo hi h.1.room).2.2.2 c
  have successful := three a b c f h i hd lo hi ac cp enough h₃.1
  exact ⟨high,fun _ _ _ width work products =>
    scan_ok _ _ _ mem (successful.choose width work products)⟩

theorem machines_explicit (hd : 0 < δ) (hh : δ ≤ 1/2) (hl : 184921 ≤ L) :
    ∃ A C D : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ m : Machine, m.n = n ∧ m.mid = s n ∧ m.bot = s (s n) ∧ ∀ ρ x : ℝ, δ ≤ ρ → ρ ≤ 1-δ → 3*(n:ℝ)*Φ n ≤ x →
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
  refine ⟨A,C,D,cp,?_⟩
  filter_upwards [all,grows.eventually all,grows.eventually (grows.eventually all)]
    with n h₁ h₂ h₃
  obtain ⟨p⟩ := h₁.2
  obtain ⟨u⟩ := h₂.2
  obtain ⟨v⟩ := h₃.2
  exact ⟨_,rfl,rfl,rfl,fun _ _ lo hi big => ready p u v hd cp enough rfl ac h₁.1 h₂.1 h₃.1 lo hi big⟩

theorem machines (hd : 0 < δ) (hh : δ ≤ 1/2) (hl : 184921 ≤ L) :
    ∃ A C D : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ m : Machine, m.n = n ∧ ∀ ρ x : ℝ, δ ≤ ρ → ρ ≤ 1-δ → 3*(n:ℝ)*Φ n ≤ x →
        let q := SharpBoundary.quotient L D n x
        (q:ℝ) ≤ x/n ∧ Ready m ρ x (factor (A+42) (Φ n)) (savingFactor n q) ((1+3*C)*q) := by
  obtain ⟨A,C,D,cp,h⟩ := machines_explicit hd hh hl
  refine ⟨A,C,D,cp,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨m,r,_,_,ok⟩ := hn
  exact ⟨m,r,ok⟩

end ThinMatmul.Cascade.Compile.Guarded
