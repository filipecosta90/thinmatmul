import GrowSetupPrice
/-! A single group count linear in the mesh logarithm is valid over
every root above the cubic lower cutoff. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
namespace ThinMatmul.Border.Grow
open Real Paired Fine
open Rate (ell)
noncomputable section
variable {δ c x K : ℝ} {t n q j I ℓ : ℕ} {a : Tail.Jobs}


theorem Partition.prepare (h : Partition x c n q j)
    (hI : pow ((n:ℝ)/2) ≤ I)
    (step : a.map Prod.fst = Dyadic.times ℝ (Tail.Toss.wide n)) :
    ∃ g : Chunks, g.length ≤ q ∧
      Setup n (grid (ell x)) (height (ell x) j) (Fine.bound (ell x)) (band n) I q
        (Fine.cutoff (ell x)) (leak (ell x)) (fun _ => c*n) (fun _ => 20*x) a g := by
  obtain ⟨g,s⟩ := Global.split_intervals step le_rfl h.length
  have l := big h.hi
  have p := h.jp
  have m := h.qp
  have k : (1:ℝ) ≤ j := by linarith
  have u := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (ell x)) k
  have v := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) q)
  have drift_eq : drift (grid (ell x)) q = (q:ℝ)*(10*ell x+7) := by
    change (q:ℝ)*(Fine.lg _ + 7) = _
    rw [grid_log]
  refine ⟨g,s.count, grid_fine h.hi,?_,?_,(pos _).le,?_,(pos _).le,s.groups,s.code_eq,
    h.stored hI,?_,?_,?_,?_⟩
  · apply pow_dvd_pow
    exact_mod_cast (show 10*(ell x:ℝ) ≤ 500*j*ell x by linarith)
  · have b := h.band_size.trans (mono (show 2*(ell x:ℝ) ≤ 500*j*ell x by linarith))
    rw [←height_eq] at b
    exact_mod_cast b
  · exact (mono (by linarith : -(100*(ell x:ℝ)) ≤ 0)).trans_eq pzero
  · intro d hd
    rw [(s.bounds d hd).1]
    exact h.pack_room (s.bounds d hd).2
  · intro d hd
    rw [(s.bounds d hd).1]
    exact h.tax
  · intro i
    change 2*Fine.lg _ + _ ≤ c*n
    rw [height_log,drift_eq]
    linarith only [h.room,u,v,l,m]
  intro i
  rw [expenditure (fun d hd => (s.bounds d hd).1),drift_eq]
  push_cast
  have lim := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr s.count) (Nat.cast_nonneg (α:=ℝ) j)).trans h.spent
  linarith only [h.reserve,h.size,lim,h.headroom,u,v,l,m,h.base]

theorem setup (hd : 0<δ) (hu : δ≤1/4) :
    ∃ K:ℝ, 1≤K ∧ ∀ {x:ℝ} {n I:ℕ} {a:Tail.Jobs}, 128≤x → 16≤ell x →
      K*(ell x:ℝ)^3 ≤ n → (n:ℝ)≤x → pow ((n:ℝ)/2) ≤ I →
      a.map Prod.fst = Dyadic.times ℝ (Tail.Toss.wide n) →
      ∃ q j:ℕ, ∃ g:Chunks, g.length≤q ∧ (q:ℝ)≤K*ell x ∧
      Setup n (grid (ell x)) (height (ell x) j) (Fine.bound (ell x)) (band n) I q
        (Fine.cutoff (ell x)) (leak (ell x))
        (fun _=>Flex.c δ*n) (fun _=>20*x) a g ∧
      (g.length:ℝ)*(14*Grid.loss (grid (ell x))) ≤ 1/2 ∧
      ∀ t:ℕ, t≤q → pow (-(150*K*(ell x:ℝ)^2)) ≤
        survival (grid (ell x)) (Fine.cutoff (ell x))^t := by
  obtain ⟨cp,cu⟩ := rates hd hu
  obtain ⟨K,kp,ok⟩ := parts cp cu
  refine ⟨K,kp,?_⟩
  intro x n I a hx hl hn nx hI step
  obtain ⟨q,j,budget,h⟩ := ok hx hl hn nx
  obtain ⟨g,cost,groups⟩ := h.prepare hI step
  exact ⟨q,j,g,cost,budget,groups,h.losses cost,fun _ ht => Partition.retain hl budget ht⟩

end
end ThinMatmul.Border.Grow
