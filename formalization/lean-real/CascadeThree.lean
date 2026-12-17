import CascadeLevel
import CascadeTarget
import TiltFill

/-! Three applications suffice, even when the child's circuit uses
the ordinary dot product at its last level. -/
namespace ThinMatmul.Cascade
open Real ShortListScale BudgetTransfer Filter
noncomputable section
variable {ρ x y z w A C δ : ℝ} {n q M r t L : ℕ}

theorem Level.tail (a : Level A C ρ x n M q y) (b : Level A C ρ y (s n) 0 r z)
    (c : Level A C ρ z (s (s n)) 0 t w) (hc : 1 ≤ C) : w ≤ q := by
  have cp := zero_le_one.trans hc
  have i : 0 < (s n:ℝ) := by exact_mod_cast a.scale.pos
  have j : 0 < (s (s n):ℝ) := by exact_mod_cast b.scale.pos
  have e := (le_div_iff₀ i).mp b.high
  have f := (le_div_iff₀ j).mp c.high
  have z₂ := zero_le_one.trans (hc.trans b.scale.weight)
  have z₃ := zero_le_one.trans (hc.trans c.scale.weight)
  have mid : (t:ℝ)*s (s n)*s n ≤ C*(C*q*ShortListScale.scale n)*ShortListScale.scale (s n) := by
    have h := mul_le_mul_of_nonneg_right (f.trans b.big) i.le
    have u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (e.trans a.big) cp) z₂
    linarith only [h,u]
  have last := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mid cp) z₃
  have goal := (div_le_iff₀ (mul_pos i j)).mp a.scale.tail
  apply le_of_mul_le_mul_right _ (mul_pos i j)
  linarith only [last,mul_le_mul_of_nonneg_right c.big (mul_pos i j).le,
    mul_le_mul_of_nonneg_right goal (Nat.cast_nonneg (α:=ℝ) q)]

theorem Level.script (a : Level A C ρ x n M q y) (b : Level A C ρ y (s n) 0 r z)
    (c : Level A C ρ z (s (s n)) 0 t w)
    (hd : 0 < δ) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ) (hc : A+42 ≤ C) (cp : 1 ≤ C)
    (enough : 2 ≤ δ*C) (hn : 513 ≤ s (s n)) :
    Result 3 ρ x n q M A ((1+3*C)*q) := by
  have terminal := c.terminal hd lo hi enough hn
  have small := b.down c hc cp (c.carry _ terminal)
  have mid := a.down b hc cp (b.carry _ small)
  obtain ⟨k,kp,P,cost,wide⟩ := a.carry _ mid
  refine ⟨k,kp,P,cost,?_⟩
  have r := (a.next b).1
  have t := (b.next c).1.trans r
  linarith only [wide,a.tail b c cp,mul_le_mul_of_nonneg_left r (zero_le_one.trans cp),
    mul_le_mul_of_nonneg_left t (zero_le_one.trans cp)]

theorem Level.three (a : Level A C ρ x n M q y) (b : Level A C ρ y (s n) 0 r z)
    (c : Level A C ρ z (s (s n)) 0 t w)
    (hd : 0 < δ) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ) (hc : A+42 ≤ C) (cp : 1 ≤ C)
    (enough : 2 ≤ δ*C) (hn : 513 ≤ s (s n)) :
    ∃ k : ℕ, 0 < k ∧ ∃ P : Rect ρ x k, P.Correct ∧
      Cost P (wideFactor n q M (A+42)) (discount n q M) ∧
      κ ρ*x + 2*κ ρ*M*q - (1+3*C)*q ≤ logb 2 k := by
  obtain ⟨k,hk,s,ok,w⟩ := a.script b c hd lo hi hc cp enough hn
  exact ⟨k,hk,s.emit.P,s.emit.ok,ok,w⟩

def ScriptTransfer (δ : ℝ) (L : ℕ) : Prop :=
  ∃ A D : ℝ, 1 ≤ A ∧ 0 ≤ D ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ ρ x : ℝ,
    δ ≤ ρ → ρ ≤ 1-δ → 3*(n:ℝ)*Φ n ≤ x →
    let q := SharpBoundary.quotient L D n x
    Φ n ≤ q ∧ x/(2*n) ≤ q ∧ (q:ℝ) ≤ x/n ∧
    ∀ M : ℕ, M^2 ≤ n →
      ∃ c : ℕ, 0 < c ∧ ∃ plan : Instructions ρ x c 3,
        Cost plan.emit.P (wideFactor n q M A) (discount n q M) ∧
        κ ρ*x + 2*κ ρ*M*q - A*q ≤ logb 2 c

def Stage (δ A C D : ℝ) (L n : ℕ) : Prop :=
  513 ≤ n ∧ ∀ ρ x : ℝ, δ ≤ ρ → ρ ≤ 1-δ → 3*(n:ℝ)*Φ n ≤ x →
    let q := SharpBoundary.quotient L D n x
    Φ n ≤ q ∧ x/(2*n) ≤ q ∧ (q:ℝ) ≤ x/n ∧
      ∀ M : ℕ, M^2 ≤ n → ∃ y, Level A C ρ x n M q y

theorem assemble (hd : 0 < δ) (hl : 184921 ≤ L) (lists : AllLists δ L) :
    ScriptTransfer δ L := by
  obtain ⟨A,ha,N,provide⟩ := lists
  obtain ⟨D,D₀,dp,d₀,N',fit⟩ := geometry_fixed hd hl ha (panel_positive ha)
  let C := max (A+42) (max D (2/δ))
  have ac : A+42 ≤ C := le_max_left ..
  have dc : D ≤ C := (le_max_left ..).trans (le_max_right ..)
  have cp : 1 ≤ C := dp.trans dc
  have enough : 2 ≤ δ*C := by
    rw [mul_comm,← div_le_iff₀ hd]
    exact (le_max_right ..).trans (le_max_right ..)
  have always : ∀ᶠ n : ℕ in atTop, Stage δ A C D₀ L n := by
    filter_upwards [eventually_scale cp,eventually_ge_atTop N,eventually_ge_atTop N',
      eventually_ge_atTop 513] with n sc big first hn
    refine ⟨hn,?_⟩
    intro ρ x lo hi large
    obtain ⟨many,low,high,fill⟩ := fit n first ρ x lo hi large
    refine ⟨many,low,high,fun M hm => ?_⟩
    obtain ⟨F,f⟩ := provide n big ρ lo hi M hm _ many
    obtain ⟨y,u,v,z⟩ := fill M F f
    exact ⟨y,make_level hn ha dc f z sc many low high⟩
  refine ⟨1+3*C,D₀,by linarith,d₀,?_⟩
  apply eventually_atTop.1
  filter_upwards [always,grows.eventually always,grows.eventually (grows.eventually always)]
    with n h₁ h₂ h₃
  intro ρ x lo hi big
  obtain ⟨many,low,high,first⟩ := h₁.2 ρ x lo hi big
  refine ⟨many,low,high,fun M hm => ?_⟩
  obtain ⟨y,a⟩ := first M hm
  obtain ⟨z,b⟩ := (h₂.2 ρ y lo hi a.room).2.2.2 0 (by simp)
  obtain ⟨w,c⟩ := (h₃.2 ρ z lo hi b.room).2.2.2 0 (by simp)
  obtain ⟨k,kp,P,cost,wide⟩ := a.script b c hd lo hi ac cp enough h₃.1
  refine ⟨k,kp,P,enlarge cost (zero_le_one.trans (width_one (by linarith))) discount_pos ?_ le_rfl,wide⟩
  unfold wideFactor
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) _

theorem ScriptTransfer.forget (h : ScriptTransfer δ L) : Transfer δ L := by
  obtain ⟨A,D,ha,hd,N,ready⟩ := h
  refine ⟨A,D,ha,hd,N,?_⟩
  intro n hn ρ x lo hi big
  obtain ⟨m,l,r,make⟩ := ready n hn ρ x lo hi big
  refine ⟨m,l,r,fun M hm => ?_⟩
  obtain ⟨k,hk,P,cost,width⟩ := make M hm
  exact ⟨k,hk,P.emit.P,P.emit.ok,cost,width⟩

theorem transfer (hd : 0 < δ) (hl : 184921 ≤ L) (lists : AllLists δ L) :
    Transfer δ L := (assemble hd hl lists).forget

end
end ThinMatmul.Cascade
