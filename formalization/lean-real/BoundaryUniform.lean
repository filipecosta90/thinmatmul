import BoundarySquare

/-! # The uniform estimate at and above the boundary

The width increment may be zero. A single cutoff works for every
increment in [0,1]. If the selected scale is below this cutoff, even
the direct multiplication of the three rounded dimensions fits.
-/
namespace ThinMatmul.SharpBoundary
open Real Filter Topology
open ShortListScale (Φ)
noncomputable section
variable {A K D κ C Δ n x q R y a b : ℝ} {m j : ℕ}

def slope (A κ : ℝ) :=
  let R := 5+2/κ^2
  (2/(3*κ))*(1+(A+1)*R)+R

def coarseCost (A κ C : ℝ) := (2+2*C)*(slope A κ)^2*2
def err (Δ x : ℝ) := Δ^2+(xi x)^2

theorem coarse (p : Inputs A κ Δ n x q) (hc : 0 ≤ C)
    (ratio : 3*x ≤ 4*n*q) (unit : Δ ≤ 1) (hx : 1 ≤ x)
    (bound : 1/n ≤ (5+2/κ^2)*(xi x+Δ^2)) :
    overhead C (gain A κ Δ n x q) n ≤ coarseCost A κ C*err Δ x := by
  let M := gain A κ Δ n x q
  have hk := p.hk
  have hn := p.hn
  have hd := p.hd
  have ha := p.hA
  have log := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hx
  have hxi : 0 ≤ xi x := by unfold xi; have := p.hx; positivity
  let r := 5+2/κ^2
  let f := 2/(3*κ)
  have rp : 0 ≤ r := by unfold r; positivity
  have fp : 0 ≤ f := by unfold f; positivity
  have inv : 1/n ≤ r*(Δ+xi x) :=
    bound.trans (mul_le_mul_of_nonneg_left (by nlinarith) rp)
  have h : (M:ℝ)/n ≤ slope A κ*(Δ+xi x) := by
    calc
      _ ≤ (f*(Δ*n+(A+1))+1)/n := div_le_div_of_nonneg_right (gain_bound p ratio) hn.le
      _ = f*(Δ+(A+1)*(1/n))+1/n := by field_simp
      _ ≤ f*((Δ+xi x)+(A+1)*(r*(Δ+xi x)))+r*(Δ+xi x) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add (by linarith)
          (mul_le_mul_of_nonneg_left inv (by positivity))) fp) inv
      _ = _ := by change _ = (f*(1+(A+1)*r)+r)*(Δ+xi x); ring
  have hM : (1:ℝ) ≤ M := by exact_mod_cast (rounding p).1
  calc
    _ ≤ (2+2*C)*((M:ℝ)/n)^2 := by
      unfold overhead
      rw [div_pow,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have hl : 1+(M:ℝ) ≤ 2*(M:ℝ)^2 := by nlinarith
      change 2*(M:ℝ)^2+C*(1+M) ≤ _
      linarith only [mul_le_mul_of_nonneg_left hl hc]
    _ ≤ (2+2*C)*(slope A κ*(Δ+xi x))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by positivity)
    _ = (2+2*C)*(slope A κ)^2*(Δ+xi x)^2 := by ring
    _ ≤ (2+2*C)*(slope A κ)^2*(2*err Δ x) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold err
      nlinarith [sq_nonneg (Δ-xi x)]
    _ = _ := by unfold coarseCost; ring

def directCount (a b κ Δ x : ℝ) :=
  2 * ⌈(2:ℝ)^(a*x)⌉₊ * ⌈(2:ℝ)^(b*x)⌉₊ * ⌈(2:ℝ)^((κ+Δ)*x)⌉₊

private theorem round_power (hy : 0 ≤ y) :
    (⌈(2:ℝ)^y⌉₊ : ℝ) ≤ (2:ℝ)^(y+1) := by
  have h := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hy
  rw [Real.rpow_add (by norm_num),Real.rpow_one]
  linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ (2:ℝ)^y)).le]

theorem direct_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (area : a+b=2)
    (hk : 0 < κ) (hd : 0 ≤ Δ) (hx : 0 ≤ x) :
    (directCount a b κ Δ x:ℝ) ≤ (2:ℝ)^(4+(2+κ+Δ)*x) := by
  unfold directCount
  push_cast
  calc
    _ ≤ (2:ℝ)*2^(a*x+1)*2^(b*x+1)*2^((κ+Δ)*x+1) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (round_power (by positivity))
        (by norm_num)) (round_power (by positivity)) (by positivity) (by positivity))
        (round_power (by positivity)) (by positivity) (by positivity)
    _ = _ := by
      rw [show (2:ℝ)*2^(a*x+1) = (2:ℝ)^(1+(a*x+1)) by
        rw [Real.rpow_add (by norm_num) 1 (a*x+1),Real.rpow_one],
        ← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
      congr 1
      linarith [congrArg (·*x) area]

def fallback (κ : ℝ) (j : ℕ) := (κ+5)*j/κ^2

theorem direct_fallback (hk : 0 < κ) (hd : 0 ≤ Δ) (unit : Δ ≤ 1)
    (hj : 513 ≤ j) (large : 3*(j:ℝ)^2*Φ j ≤ x) (small : selected κ Δ x < j)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (area : a+b=2) (bound : fallback κ j ≤ R) :
    (directCount a b κ Δ x:ℝ) ≤ (2:ℝ)^((2+R*err Δ x)*x) := by
  classical
  have p : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hΦ : 1 ≤ (Φ j:ℝ) := by
    have h := (BlockVariance.parameters hj).1
    exact_mod_cast Nat.mul_pos (by omega : 0 < j) (by omega : 0 < BlockVariance.sigma j)
  have le : (j:ℝ) ≤ x := by
    have := le_mul_of_one_le_right (show (0:ℝ) ≤ 3*(j:ℝ)^2 by positivity) hΦ
    nlinarith
  have pos := p.trans le
  have e : κ < Δ*√(j:ℝ) := by
    apply lt_of_not_ge
    intro h
    have ok : Fits κ Δ x j := ⟨by omega,large,h⟩
    exact (not_le_of_gt small) (Nat.le_findGreatest (Nat.le_floor le) ok)
  have step := pow_le_pow_left₀ hk.le e.le 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at step
  have pay : κ+5 ≤ R*err Δ x := by
    calc
      _ ≤ fallback κ j * Δ^2 := by
        unfold fallback
        rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
        linarith only [mul_le_mul_of_nonneg_left step (by positivity : 0 ≤ κ+5)]
      _ ≤ R*err Δ x := mul_le_mul bound (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
        (le_trans (by unfold fallback; positivity) bound)
  have xp : 0 ≤ x := by linarith
  apply (direct_bound ha hb area hk hd xp).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [mul_le_mul_of_nonneg_right pay xp,mul_le_mul_of_nonneg_right unit xp]

/-- All conditions depending on the fixed constants hold from
a single integer cutoff onwards. -/
def Prepared (A K D κ : ℝ) (j : ℕ) :=
  513 ≤ j ∧ ∀ m : ℕ, j ≤ m →
    (K+D+1)*8*GroupedWidth.overhead m ≤ 1/4 ∧
    6 ≤ √(m:ℝ) ∧ 4*(A+1) ≤ κ*√(m:ℝ)

theorem cutoff (A K D : ℝ) (hk : 0 < κ) :
    ∃ j, Prepared A K D κ j := by
  have low := GroupedWidth.overhead_zero.const_mul ((K+D+1)*8)
  rw [mul_zero] at low
  have root := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have all : ∀ᶠ m : ℕ in atTop, (K+D+1)*8*GroupedWidth.overhead m ≤ 1/4 ∧
      6 ≤ √(m:ℝ) ∧ 4*(A+1) ≤ κ*√(m:ℝ) := by
    filter_upwards [low.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
      root.eventually (eventually_ge_atTop 6),
      root.eventually (eventually_ge_atTop (4*(A+1)/κ))] with m h r s
    exact ⟨h.le,r,by rw [mul_comm κ]; exact (div_le_iff₀ hk).mp s⟩
  obtain ⟨j,h⟩ := eventually_atTop.mp all
  exact ⟨max 513 j,le_max_left _ _,fun m hm => h m ((le_max_right _ _).trans hm)⟩

def Step (A K D κ C Δ x R : ℝ) :=
  let n := selected κ Δ x
  let q := quotient K D n x
  513 ≤ n ∧ 3*(n:ℝ)^2*Φ n ≤ x ∧ Φ n ≤ q ∧
  ∃ M : ℕ, 1 ≤ M ∧ (M:ℝ)^2 ≤ n ∧
    (⌈(2:ℝ)^((κ+Δ)*x)⌉₊:ℝ) ≤ (2:ℝ)^(κ*x+2*κ*M*q-A*x/n) ∧
    (2:ℝ)^(2*x+2*(M:ℝ)^2*q/n+C*((Φ n:ℝ)+M*q/(n:ℝ))) ≤ (2:ℝ)^((2+R*err Δ x)*x)

theorem coarse_step (hA : 0 ≤ A) (hK : 0 ≤ K) (hD : 0 ≤ D) (hk : 0 < κ)
    (hc : 0 ≤ C) (hd : 0 ≤ Δ) (unit : Δ ≤ 1) (cut : Prepared A K D κ j)
    (room : j ≤ selected κ Δ x) (bound : coarseCost A κ C ≤ R) :
    Step A K D κ C Δ x R := by
  classical
  let n := selected κ Δ x
  let q := quotient K D n x
  have hn : 513 ≤ n := cut.1.trans room
  have hit : Fits κ Δ x n := Nat.findGreatest_of_ne_zero
    (P := Fits κ Δ x) (n := ⌊x⌋₊) (show selected κ Δ x = n from rfl) (by omega)
  have budget := hit.2.1
  have next := selected_max hn
  have np : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : 1 ≤ (Φ n:ℝ) := by
    have h := (BlockVariance.parameters hn).1
    exact_mod_cast Nat.mul_pos (by omega : 0 < n) (by omega : 0 < BlockVariance.sigma n)
  have fill : (n:ℝ) ≤ x := by
    have := le_mul_of_one_le_right (show (0:ℝ) ≤ 3*(n:ℝ)^2 by positivity) hp
    nlinarith
  have xp : 0 < x := by linarith
  have pos : (0:ℝ) < n := by linarith
  obtain ⟨small,size,slack⟩ := cut.2 n room
  obtain ⟨cap,low⟩ := quotient_bounds hK hD hn budget
  have ratio : 3*x ≤ 4*n*(q:ℝ) := by
    have e : 3/4 ≤ n*(q:ℝ)/x := (show (3:ℝ)/4 ≤ 1-(K+D+1)*8*GroupedWidth.overhead n
      by linarith).trans low
    linarith only [(le_div_iff₀ xp).mp e]
  have qf : (Φ n:ℝ) ≤ q := by
    apply le_of_mul_le_mul_left _ pos
    have a := mul_le_mul_of_nonneg_right
      (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith) (Nat.cast_nonneg (Φ n))
    linarith only [a,ratio,budget,show 0 ≤ (n:ℝ)*(Φ n:ℝ) by positivity]
  have p : Inputs A κ Δ n x q := ⟨hA,hk,hd,pos,xp,by linarith⟩
  obtain ⟨lo,hi⟩ := admissible p ratio hit.2.2 size slack
  refine ⟨hn,budget,by exact_mod_cast qf,_,lo,hi,?_,?_⟩
  · apply (round_power (by positivity : 0 ≤ (κ+Δ)*x)).trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have e : 1 ≤ x/n := (one_le_div pos).mpr fill
    exact (add_le_add_right e _).trans (width p)
  · have bound' := (cost (q := q) (m := gain A κ Δ n x q) pos xp hc budget cap).trans
      ((coarse p hc ratio unit (np.trans fill) (maximal_bound hk hn budget next)).trans
        (mul_le_mul_of_nonneg_right bound (by unfold err; positivity)))
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [add_mul 2,add_assoc]
    exact add_le_add_right ((div_le_iff₀ xp).mp bound') _

/-- A finite test for choosing the gain or the direct fallback.
The latter uses the rounded dimensions of all three sides. -/
theorem uniform_at (hA : 0 ≤ A) (hK : 0 ≤ K) (hD : 0 ≤ D) (hk : 0 < κ)
    (hc : 0 ≤ C) (hd : 0 ≤ Δ) (unit : Δ ≤ 1) (cut : Prepared A K D κ j)
    (large : 3*(j:ℝ)^2*Φ j ≤ x) (bound : max (coarseCost A κ C) (fallback κ j) ≤ R) :
    Step A K D κ C Δ x R ∨
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=2 →
      (directCount a b κ Δ x:ℝ) ≤ (2:ℝ)^((2+R*err Δ x)*x) := by
  by_cases h : j ≤ selected κ Δ x
  · exact .inl (coarse_step hA hK hD hk hc hd unit cut h ((le_max_left _ _).trans bound))
  · exact .inr (fun _ _ ha hb area => direct_fallback hk hd unit cut.1 large
      (lt_of_not_ge h) ha hb area ((le_max_right _ _).trans bound))

theorem uniform (hA : 0 ≤ A) (hK : 0 ≤ K) (hD : 0 ≤ D) (hk : 0 < κ)
    (hc : 0 ≤ C) :
    ∃ R X : ℝ, 0 < R ∧ ∀ x : ℝ, X ≤ x → ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 →
      Step A K D κ C Δ x R ∨
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=2 →
        (directCount a b κ Δ x:ℝ) ≤ (2:ℝ)^((2+R*err Δ x)*x) := by
  obtain ⟨j,cut⟩ := cutoff A K D hk
  have jp : 0 < j := by have := cut.1; omega
  refine ⟨max (coarseCost A κ C) (fallback κ j),3*(j:ℝ)^2*Φ j,?_,?_⟩
  · exact lt_of_lt_of_le (by unfold fallback; positivity) (le_max_right _ _)
  · exact fun _ x _ hd unit => uniform_at hA hK hD hk hc hd unit cut x le_rfl

open GroupedWidth (Program)
universe u

/-- The square-input program from the widened transfer, simultaneously
for all increments in [0,1] and with the target width rounded upwards.
When the selected scale falls below the transfer cutoff use the direct
program, including when the admissible set is empty. -/
theorem uniform_program {start : ℕ} (hK : 0 ≤ K) (hD : 0 ≤ D) (hA : 0 ≤ A) (hc : 0 ≤ C)
    (build : Wider.{u} K D A C start) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ N : ℕ in atTop, ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 →
      ∀ (F : Type u) [Field F], ∃ P : Program F N ⌈(N:ℝ)^(1/2+Δ)⌉₊, P.Correct ∧
        (P.work:ℝ) ≤ (N:ℝ)^(2+R*err Δ (logb 2 (N:ℝ))) := by
  have hk : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨j,good⟩ := cutoff A K D hk
  let t := max start j
  have cut : Prepared A K D (1/2) t := ⟨good.1.trans (le_max_right _ _),
    fun m h => good.2 m ((le_max_right _ _).trans h)⟩
  let R := max (coarseCost A (1/2) C) (fallback (1/2) t)
  have tp : 0 < t := lt_of_lt_of_le (by decide) cut.1
  have hx : Tendsto (fun N : ℕ => logb 2 (N:ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  refine ⟨R,lt_of_lt_of_le (by unfold fallback; positivity) (le_max_right _ _),?_⟩
  filter_upwards [hx.eventually (eventually_ge_atTop (3*(t:ℝ)^2*Φ t)),eventually_gt_atTop 0]
    with N size np
  let x := logb 2 (N:ℝ)
  have hp : 0 < (N:ℝ) := by exact_mod_cast np
  have pow (a : ℝ) : (N:ℝ)^a = (2:ℝ)^(a*x) := by
    rw [mul_comm a,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_logb
      (by norm_num : (0:ℝ) < 2) (by norm_num) hp]
  intro Δ hd unit F _
  let n := selected (1/2) Δ x
  by_cases big : t ≤ n
  · obtain ⟨_,budget,_,M,lo,hi,width,work⟩ :=
      coarse_step hA hK hD hk hc hd unit cut big (le_max_left _ (fallback (1/2) t))
    obtain ⟨k,B,ok,wide,cost⟩ :=
      build N n M ((le_max_left _ _).trans big) lo (by exact_mod_cast hi) budget F
    have fit : ⌈(N:ℝ)^(1/2+Δ)⌉₊ ≤ k := by
      rw [pow]
      exact_mod_cast width.trans wide
    refine ⟨.crop fit B,Program.crop_correct fit B ok,?_⟩
    rw [pow (2+R*err Δ (logb 2 (N:ℝ)))]
    apply cost.trans
    rw [← add_assoc]
    exact work
  · have bill := direct_fallback hk hd unit cut.1 size (lt_of_not_ge big)
      (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
      (le_max_right (coarseCost A (1/2) C) _)
    refine ⟨.direct,Program.direct_correct,?_⟩
    rw [pow (2+R*err Δ (logb 2 (N:ℝ)))]
    apply le_trans _ bill
    unfold directCount
    rw [← pow 1,Real.rpow_one,Nat.ceil_natCast,← pow (1/2+Δ)]
    simp only [Program.work,sq,mul_assoc]
    exact le_rfl

end
end ThinMatmul.SharpBoundary
