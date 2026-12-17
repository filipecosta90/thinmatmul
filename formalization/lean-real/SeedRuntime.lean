import SeedReplay

/-! A single integer procedure from the retained prime-local records
to the three-level search. The shape and mask certificates are erased.
The proof works for every choice of valid local records. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
namespace ThinMatmul.Cascade.Compile.Guarded
open BudgetTransfer ShortListScale Filter
variable {n i j N L t : ℕ} {ρ x A C D : ℝ}

structure Material (n i j t L N : ℕ) where
  top : Flat.Input n t L N
  mid : Flat.Input i t L N
  bot : Flat.Input j t L N

def Material.load (g : Material n i j t L N) : Shared n i j N (Flat.scaleCost L) L :=
  ⟨g.top.strips,g.mid.strips,g.bot.strips⟩

def Material.run (a b K W R : ℕ) (g : Material n i j t L (a*b)) :=
  g.load.run a b K W R

theorem Material.count (g : Material n i j t L N) :
    g.load.count ≤ 6*(8*N).log2 := by
  have p := shelf_bound _ g.top.short
  have q := shelf_bound _ g.mid.short
  have r := shelf_bound _ g.bot.short
  unfold Shared.count load
  dsimp only
  omega

theorem obtain_answer (ht : 2 ≤ t) (eq : A = catalogCost L (Flat.scaleCost L) + 2)
    (cp : 1 ≤ C) (enough : 2 ≤ (1/(t:ℝ))*C) (ac : A+42 ≤ C)
    (h₁ : Available (1/(t:ℝ)) A C D L n) (h₂ : Available (1/(t:ℝ)) A C D L (s n))
    (h₃ : Available (1/(t:ℝ)) A C D L (s (s n)))
    (lo : 1/(t:ℝ) ≤ ρ) (hi : ρ ≤ 1-1/(t:ℝ)) (big : 3*(n:ℝ)*Φ n ≤ x)
    (g : Material n (s n) (s (s n)) t L (rows ρ x * cols ρ x)) :
    let q := SharpBoundary.quotient L D n x
    let H := factor (A+42) (Φ n)
    (q:ℝ) ≤ x/n ∧ ∀ K W R : ℕ,
      (K:ℝ) ≤ (2:ℝ)^(κ ρ*x-(1+3*C)*q) → vol x*H ≤ W →
      vol x*(1+H*savingFactor n q) ≤ R →
        ∃ p, g.run (rows ρ x) (cols ρ x) K W R = some p := by
  subst A
  obtain ⟨p,hp,a,ea⟩ := near g.top ht lo hi
  obtain ⟨u,hu,b,eb⟩ := near g.mid ht lo hi
  obtain ⟨v,hv,c,ec⟩ := near g.bot ht lo hi
  obtain ⟨_,_,high,make⟩ := h₁.2 ρ x lo hi big
  obtain ⟨y,f⟩ := make a
  obtain ⟨z,h⟩ := (h₂.2 ρ y lo hi f.1.room).2.2.2 b
  obtain ⟨w,o⟩ := (h₃.2 ρ z lo hi h.1.room).2.2.2 c
  have hd : 0 < 1/(t:ℝ) := by have : 0 < t := Nat.lt_of_lt_of_le (by decide) ht; positivity
  have ok := three a b c f h o hd lo hi ac cp enough h₃.1
  refine ⟨high,?_⟩
  intro K W R width work products
  have mem : (p,u,v) ∈ g.load.stacks :=
    mem_cross _ hp (mem_cross _ hu hv)
  apply scan_mem _ _ _ _ _ _ _ _ (List.mem_map_of_mem (f:=pagedTriple) mem)
  rw [on_list _ _ _ _ _ _ _ _ (match_trials ea eb ec _ _),search_eq]
  exact ok.choose width work products

theorem materialized (ht : 2 ≤ t) (hl : 184921 ≤ L) :
    ∃ A C D : ℝ, 1 ≤ C ∧ A = catalogCost L (Flat.scaleCost L) + 2 ∧
      ∀ᶠ n : ℕ in atTop, (∀ N, Nonempty (Material n (s n) (s (s n)) t L N)) ∧
        ∀ ρ x : ℝ, 1/(t:ℝ) ≤ ρ → ρ ≤ 1-1/(t:ℝ) → 3*(n:ℝ)*Φ n ≤ x →
          let q := SharpBoundary.quotient L D n x
          let H := factor (A+42) (Φ n)
          ∀ g : Material n (s n) (s (s n)) t L (rows ρ x * cols ρ x),
            (q:ℝ) ≤ x/n ∧ ∀ K W R : ℕ,
              (K:ℝ) ≤ (2:ℝ)^(κ ρ*x-(1+3*C)*q) → vol x*H ≤ W →
              vol x*(1+H*savingFactor n q) ≤ R →
                ∃ p, g.run (rows ρ x) (cols ρ x) K W R = some p := by
  obtain ⟨N,build⟩ := Flat.prepare hl ht
  let A := catalogCost L (Flat.scaleCost L)+2
  have h : 6*(L:ℝ)+4 ≤ catalogCost L (Flat.scaleCost L) := le_max_left _ _
  have ha : 1 ≤ A := by unfold A; linarith [Nat.cast_nonneg (α:=ℝ) L]
  have hd : 0 < 1/(t:ℝ) := by
    have : 0<t := by omega
    positivity
  obtain ⟨C,D,cp,_,ac,enough,good⟩ := levels hd hl ha
  have all := good.and (eventually_ge_atTop N)
  refine ⟨A,C,D,cp,rfl,?_⟩
  filter_upwards [all,grows.eventually all,grows.eventually (grows.eventually all)]
    with n h₁ h₂ h₃
  constructor
  · intro m
    obtain ⟨p⟩ := Flat.Input.available hl (build _ h₁.2) m
    obtain ⟨u⟩ := Flat.Input.available hl (build _ h₂.2) m
    obtain ⟨v⟩ := Flat.Input.available hl (build _ h₃.2) m
    exact ⟨p,u,v⟩
  exact fun _ _ lo hi big => obtain_answer ht rfl cp enough ac h₁.1 h₂.1 h₃.1 lo hi big

end ThinMatmul.Cascade.Compile.Guarded
