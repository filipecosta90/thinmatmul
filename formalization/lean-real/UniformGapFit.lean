import UniformGapCapacity

/-! The threshold in K is fixed by the desired exponent. The absolute
size threshold in the root estimates depends only on the shape and
tensor power. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4800
namespace ThinMatmul.WordRAM.FixedGap
open Real Filter Cascade
variable {A B γ ε Y δ : ℝ} {C D G N t j k e : ℕ}

structure Stable (A B : ℝ) (N t : ℕ) : Prop where
  large : 1 < N
  base : windowRatio B ≤ lg N
  measure : 3 ≤ cut B N
  logarithm : ⌈logb 2 (N:ℝ)⌉₊ ≤ 2*root ⌈(N:ℝ)^A⌉₊ t

theorem stable (ha : 0 < A) (hb : 0 < B) (ht : 0 < t) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Stable A B N t := by
  have grow : Tendsto lg atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [eventually_gt_atTop (1:ℕ),grow.eventually (eventually_ge_atTop (windowRatio B)),
    grow.eventually (eventually_ge_atTop (3/fraction B)),log_steps ha ht] with N n win p logs
  refine ⟨n,win,?_,logs⟩
  apply Nat.le_floor
  rw [Nat.cast_ofNat,mul_comm]
  exact (div_le_iff₀ (fraction_pos hb)).mp p

theorem install (ha : 0 < A) (hb : 0 < B) (sum : A+B=2)
    (ht : 0 < t) (ep : 0 < ε) (fit : ε ≤ A*B/2)
    (hen : Stable A B N t) (size : Gap.cutoff t * penalty ε ≤ lg N)
    (start : 2*Y ≤ lg (root ⌈(N:ℝ)^A⌉₊ t))
    (s : Graded) (h : s.Covers j ((min (B/(A+B)) (1-B/(A+B)))/4) (ε/4) Y)
    (cost : Named.price (1+2*s.rate) G ≤ root ⌈(N:ℝ)^A⌉₊ t)
    (he : 0 < e) (le : (e:ℝ) ≤ (N:ℝ)^(A*B/2-ε)) :
    let d := ⌈(N:ℝ)^A⌉₊
    let f := ⌈(N:ℝ)^B⌉₊
    let D := 1+2*s.rate
    Orders A B (A*B/2-ε) d e f (measured N f) t N D G ∧
      ∀ g, 0 < g → g ≤ measured N f → s.Active j (request d e f g t D) := by
  intro d f D
  let γ := A*B/2-ε
  have hg : 0 ≤ γ := sub_nonneg.mpr fit
  have gap : γ < A*B/(A+B) := by rw [sum];exact sub_lt_self _ ep
  have de : A*B/(A+B)-γ = ε := by rw [sum];unfold γ;ring
  have hn := hen.large
  have hn' : 1 < (N:ℝ) := by exact_mod_cast hn
  have dp := (lg_ceiling hn ha ht).1
  have fp := (lg_ceiling hn hb ht).1
  have side {x : ℝ} (good : A*B/(A+B) ≤ x) : e ≤ ⌈(N:ℝ)^x⌉₊ := by
    exact Nat.cast_le (α:=ℝ) |>.mp (le.trans
      ((rpow_le_rpow_of_exponent_le hn'.le (gap.le.trans good)).trans (Nat.le_ceil _)))
  have ab : 0 < A+B := by positivity
  have row : e ≤ d := side ((div_le_iff₀ ab).mpr (by nlinarith))
  have col : e ≤ f := side ((div_le_iff₀ ab).mpr (by nlinarith))
  obtain ⟨room,grow⟩ := Gap.window_bound ep (small sum fit) t
  have w := (window_of_size hb (show 0 < ε/4 by positivity) hn' hen.base
    (room.trans size) dp (Nat.le_ceil ((N:ℝ)^B))).measured hb rfl hen.measure
  have H := scaled_shape ha hb hg gap ht hn (by rw [de];exact grow.trans size)
    he le (h:=measured N f) (by rw [de];exact w.tiny)
  dsimp only at H
  rw [show 2*(A*B/(A+B)-γ)/(A+B) = ε by rw [de,sum];ring] at H
  have serve (g : ℕ) (pos : 0 < g) (ok : g ≤ measured N f) :
      Quoted (request d e f g t D) ∧ s.Active j (request d e f g t D) :=
    s.install H h dp he fp pos ok start
  have space : Window N B ((A*B/(A+B)-γ)/4) d f (measured N f) := by rw [de];exact w
  exact ⟨⟨dp,he,fp,row,col,ht,space,cost,fun g pg gl => (serve g pg gl).1⟩,
    fun g pg gl => (serve g pg gl).2⟩

end ThinMatmul.WordRAM.FixedGap
