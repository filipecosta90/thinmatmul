import TiltCarry

/-! A guarded trial that permits a different row multiplier at the root. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real Filter
variable {A C D ρ δ x y z H S E w : ℝ} {M q n u v L m d r t : ℕ}

def Entrance (a : Lookup n M L ρ A) (C x y : ℝ) (q : ℕ) :=
  Level A C ρ x n M q y ∧
  ∀ {d : ℕ} (t : Book L ρ A d) (E : ℝ), Done t y (factor 1 (Φ n)) (savingFactor n q) E →
    Witness (run a t.run) (n :: profile t) ρ x (wideFactor n q M (A+42))
      (discount n q M) (E+C*q-2*κ ρ*M*q)

theorem three (a : Lookup n M L ρ A) (b : Reader (s n) L ρ A)
    (c : Reader (s (s n)) L ρ A)
    (p : Entrance a C x y q) (u : Pass b C y z r) (v : Pass c C z w t)
    (hd : 0 < δ) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ)
    (hc : A+42 ≤ C) (cp : 1 ≤ C) (enough : 2 ≤ δ*C) (hn : 513 ≤ s (s n)) :
    Witness (run a (Book.more (s n) b (.more (s (s n)) c .stop)).run)
        [n,s n,s (s n)] ρ x (wideFactor n q M (A+42)) (discount n q M)
        ((1+3*C)*q-2*κ ρ*M*q) := by
  have base := stop v.1 hd lo hi enough hn (L:=L)
  have small := down u.1 v.1 hc cp (v.2 _ _ base)
  have mid := descend p.1 u.1 hc cp (u.2 _ _ small)
  have hit := p.2 _ _ mid
  intro m hm
  obtain ⟨xs,mem,P,eq,cost,wide⟩ := hit m hm
  refine ⟨xs,mem,P,eq,cost,?_⟩
  have rle := (p.1.next u.1).1
  have tle := (u.1.next v.1).1.trans rle
  linarith only [wide,p.1.tail u.1 v.1 cp,mul_le_mul_of_nonneg_left rle (zero_le_one.trans cp),
    mul_le_mul_of_nonneg_left tle (zero_le_one.trans cp)]

def OuterLevels (δ A C D : ℝ) (L n : ℕ) : Prop :=
  513 ≤ n ∧ ∀ ρ x : ℝ, δ ≤ ρ → ρ ≤ 1-δ → 3*(n:ℝ)*Φ n ≤ x →
    let q := SharpBoundary.quotient L D n x
    Φ n ≤ q ∧ x/(2*n) ≤ q ∧ (q:ℝ) ≤ x/n ∧
      ∀ M : ℕ, M^2 ≤ n → ∀ a : Lookup n M L ρ A, ∃ y, Entrance a C x y q

theorem outer_levels (hd : 0 < δ) (hl : 184921 ≤ L) (ha : 1 ≤ A) :
    ∃ C D : ℝ, 1 ≤ C ∧ 0 ≤ D ∧ A+42 ≤ C ∧ 2 ≤ δ*C ∧
      ∀ᶠ n : ℕ in atTop, OuterLevels δ A C D L n ∧ Available δ A C D L n := by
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
  constructor <;> refine ⟨hn,?_⟩ <;> intro ρ x lo hi large <;>
    obtain ⟨many,low,high,fill⟩ := fit n big ρ x lo hi large
  · refine ⟨many,low,high,fun M _ a => ?_⟩
    obtain ⟨y,u,v,z⟩ := fill M _ (a _ many).valid
    exact ⟨y,make_level hn ha bc (a _ many).valid z sc many low high,
      fun {_} _ _ h => carry a hn ha bc many high z h⟩
  · refine ⟨many,low,high,fun a => ?_⟩
    obtain ⟨y,u,v,z⟩ := fill 0 _ (a _ many).valid
    exact ⟨y,make_level hn ha bc (a _ many).valid z sc many low high,
      fun {_} _ _ h => Guarded.carry a hn ha bc many high z h⟩

end ThinMatmul.Cascade.Compile.Guarded.First
