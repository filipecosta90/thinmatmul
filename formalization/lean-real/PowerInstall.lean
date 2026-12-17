import GuardedGap

/-! Choose one degree for every fixed positive gap on the same
aspect interval. This permits the tensor power to precede the gap. -/
namespace ThinMatmul.WordRAM
open Filter Real Cascade
variable {A B δ ρ ε y Y : ℝ} {d e f g h t k : ℕ}

def Graded.plans (s : Graded) : Plans :=
  fun a b c _ => (s.generate a b c).map Offer.middle

def Graded.Active (s : Graded) (k : ℕ) (q : Request) : Prop :=
  s.plans.backend.Meets q ∧ s.fee q.a q.b q.c ≤ 3^k*(q.a*q.c)^k

theorem Graded.install (s : Graded) (H : ThinShape δ ρ ε y d e f h t)
    (supply : s.Covers k (δ/4) (ε/4) Y)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hg : 0 < g) (fit : g ≤ h) (large : 2*Y ≤ lg (root d t)) :
    let q := request d e f g t (1+2*s.rate)
    Quoted q ∧ s.Active k q := by
  let P := fun a b c (u : Offer a b c) => s.offer a b c = some u ∧ s.fee a b c ≤ 3^k*(a*c)^k
  have source : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ∀ r x : ℝ,
      δ/4 ≤ r → r ≤ 1-δ/4 → 0 ≤ x → Y ≤ x →
      2*(1-r)*x = lg a → 2*r*x = lg c → lg b ≤ (κ r-ε/4)*x →
      ∃ u : Offer a b c, P a b c u ∧ u.Good s.rate := by
    intro a b c ha hb hc r x lo hi xp high ea ec room
    obtain ⟨u,p,w,cost⟩ := supply a b c ha hb hc r x lo hi xp high ea ec room
    refine ⟨u,⟨p,cost.trans ?_⟩,w⟩
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by have := Nat.mul_pos ha hc;omega) _
  obtain ⟨u,⟨hit,bill⟩,a,b⟩ := root_for (P:=P) H source hd he hf hg fit large
  exact ⟨⟨u,a,b⟩,Plans.meets (Plans.served (s:=u.middle) (by simp [plans,generate_eq,hit]) a),bill⟩

theorem graded_orders (ha : 0 < A) (hb : 0 < B) (sum : A+B=2) :
    ∃ (k : ℕ) (R : ℝ), 1 ≤ R ∧ ∀ t G : ℕ, 0 < t → ∀ ε : ℝ, 0 < ε → ε ≤ A*B/2 →
      ∃ (s : Graded) (D : ℕ), 0 < D ∧ (D:ℝ) ≤ (2:ℝ)^(R * penalty (ε/4)) ∧
      ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^(A*B/2-ε) →
      let d := ⌈(N:ℝ)^A⌉₊
      let f := ⌈(N:ℝ)^B⌉₊
      Orders A B (A*B/2-ε) d e f (measured N f) t N D G ∧
        ∀ g, 0 < g → g ≤ measured N f → s.Active k (request d e f g t D) := by
  let ρ := B/(A+B)
  let δ := min ρ (1-ρ)
  have hd : 0 < δ := by
    have hp : ρ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    exact lt_min (by unfold ρ;positivity) (by linarith)
  have hs : δ ≤ 1/2 := by unfold δ; linarith [min_le_left ρ (1-ρ),min_le_right ρ (1-ρ)]
  obtain ⟨k,R,p,all⟩ := graded_gap (show 0 < δ/4 by positivity) (by linarith)
  refine ⟨k,R,p,?_⟩
  intro t G ht ε he small
  have mid : ε ≤ 1 := by nlinarith [sq_nonneg (A-B)]
  obtain ⟨s,Y,supply,bound⟩ := all (ε/4) (by positivity) (by linarith)
  let D := 1+2*s.rate
  let γ := A*B/2-ε
  have hg : 0 ≤ γ := sub_nonneg.mpr small
  have gap : γ < A*B/(A+B) := by rw [sum];exact sub_lt_self _ he
  obtain ⟨_,_,_,_,_,grow⟩ := eventual_measured ha hb hg gap ht
  have size : Tendsto lg atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  refine ⟨s,D,by unfold D;omega,bound,?_⟩
  filter_upwards [grow,Backend.big_root ha ht (Named.price D G),
    Backend.big_root ha ht ⌈(2:ℝ)^(2*Y)⌉₊,eventually_gt_atTop (1:ℕ),
    size.eventually (eventually_ge_atTop (4*t/(A*B/(A+B)-γ)))] with N current bill length hn maxN
  intro e ep le d f
  obtain ⟨dp,fp,short,fit,w,_⟩ := current e ep le
  have large : 2*Y ≤ lg (root d t) := by
    have peak := (Nat.le_ceil ((2:ℝ)^(2*Y))).trans (Nat.cast_le.mpr length)
    exact (le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2)
      ((by positivity : (0:ℝ)<(2:ℝ)^(2*Y)).trans_le peak)).mpr peak
  have H := scaled_shape ha hb hg gap ht hn maxN ep le w.tiny
  dsimp only at H
  rw [show 2*(A*B/(A+B)-γ)/(A+B) = ε by rw [sum];unfold γ;ring] at H
  have serve (g : ℕ) (pos : 0 < g) (ok : g ≤ measured N f) :
      Quoted (request d e f g t D) ∧ s.Active k (request d e f g t D) :=
    s.install H supply dp ep fp pos ok large
  exact ⟨⟨dp,ep,fp,short,fit,ht,w,bill,fun g pg gl => (serve g pg gl).1⟩,
    fun g pg gl => (serve g pg gl).2⟩

end ThinMatmul.WordRAM

