import CatalogCarry
import CatalogChoose

/-! The three readers are fixed before the input scale x. At every
scale there is a successful record for those very readers. -/
namespace ThinMatmul.Cascade.Compile
open Real ShortListScale BudgetTransfer Filter
variable {L n q r t d n₁ n₂ : ℕ} {A C D δ ρ x y z w E : ℝ}

abbrev Reader (n L : ℕ) (ρ A : ℝ) := ∀ q, Φ n ≤ q → Realized n q L ρ A

def layers (n n₁ n₂ : ℕ) (a : Reader n L ρ A) (b : Reader n₁ L ρ A)
    (c : Reader n₂ L ρ A) : Book L ρ A 3 :=
  .more n a (.more n₁ b (.more n₂ c .stop))

def Pass (g : Reader n L ρ A) (C x y : ℝ) (q : ℕ) :=
  Level A C ρ x n 0 q y ∧
  ∀ {d : ℕ} (tail : Book L ρ A d) (E : ℝ), Done tail y (factor 1 (Φ n)) (savingFactor n q) E →
    Done (.more n g tail) x (wideFactor n q 0 (A+42)) (savingFactor n q) (E+C*q)

theorem three (a : Reader n L ρ A) (b : Reader (s n) L ρ A)
    (c : Reader (s (s n)) L ρ A)
    (p : Pass a C x y q) (u : Pass b C y z r) (v : Pass c C z w t)
    (hd : 0 < δ) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ)
    (hc : A+42 ≤ C) (cp : 1 ≤ C) (enough : 2 ≤ δ*C) (hn : 513 ≤ s (s n)) :
    Done (layers n (s n) (s (s n)) a b c) x (factor (A+42) (Φ n)) (savingFactor n q)
      ((1+3*C)*q) := by
  have base := stop v.1 hd lo hi enough hn (L:=L)
  have small := down u.1 v.1 hc cp (v.2 _ _ base)
  have mid := down p.1 u.1 hc cp (u.2 _ _ small)
  have hit := p.2 _ _ mid
  rw [wide_zero] at hit
  intro m hm
  obtain ⟨xs,mem,P,eq,cost,wide⟩ := hit m hm
  refine ⟨xs,mem,P,eq,cost,?_⟩
  have rle := (p.1.next u.1).1
  have tle := (u.1.next v.1).1.trans rle
  linarith only [wide,p.1.tail u.1 v.1 cp,mul_le_mul_of_nonneg_left rle (zero_le_one.trans cp),
    mul_le_mul_of_nonneg_left tle (zero_le_one.trans cp)]

def Available (δ A C D : ℝ) (L n : ℕ) : Prop :=
  513 ≤ n ∧ ∀ ρ x : ℝ, δ ≤ ρ → ρ ≤ 1-δ → 3*(n:ℝ)*Φ n ≤ x →
    let q := SharpBoundary.quotient L D n x
    Φ n ≤ q ∧ x/(2*n) ≤ q ∧ (q:ℝ) ≤ x/n ∧
      ∀ a : Reader n L ρ A, ∃ y, Pass a C x y q

theorem levels (hd : 0 < δ) (hl : 184921 ≤ L) (ha : 1 ≤ A) :
    ∃ C D : ℝ, 1 ≤ C ∧ 0 ≤ D ∧ A+42 ≤ C ∧ 2 ≤ δ*C ∧
      ∀ᶠ n : ℕ in atTop, Available δ A C D L n := by
  obtain ⟨B,D,bp,dp,N,fit⟩ := geometry_fixed hd hl ha (panel_positive ha)
  let C := max (A+42) (max B (2/δ))
  have ac : A+42 ≤ C := le_max_left ..
  have bc : B ≤ C := (le_max_left ..).trans (le_max_right ..)
  have cp : 1 ≤ C := bp.trans bc
  have enough : 2 ≤ δ*C := by
    rw [mul_comm,← div_le_iff₀ hd]
    exact (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,D,cp,dp,ac,enough,?_⟩
  filter_upwards [eventually_scale cp,eventually_ge_atTop N,eventually_ge_atTop 513]
    with n sc big hn
  refine ⟨hn,?_⟩
  intro ρ x lo hi large
  obtain ⟨many,low,high,fill⟩ := fit n big ρ x lo hi large
  refine ⟨many,low,high,fun a => ?_⟩
  obtain ⟨y,u,v,z⟩ := fill 0 _ (a _ many).valid
  exact ⟨y,make_level hn ha bc (a _ many).valid z sc many low high,
    fun {_} _ _ h => carry a hn ha bc many z h⟩

end ThinMatmul.Cascade.Compile
