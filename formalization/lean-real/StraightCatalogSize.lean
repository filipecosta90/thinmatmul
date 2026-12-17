import StraightCatalogSampler

/-! An upper bound for the actual materialized lists even on shape
guesses later rejected by the search. The exponent is independent of
the power, the array count and the aspect ratio. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ThinMatmul.BudgetTransfer
open ShortListScale GroupedRect.Combine Straight
variable {n q N u v L m : ℕ} {ρ A : ℝ}

structure Degree (n L : ℕ) (A : ℝ) (m : ℕ) : Prop where
  size : A ≤ m
  copies : 2*(L:ℝ)*scale n+A ≤ m
  sides : 2*(n:ℝ)+A ≤ m

theorem degree_exists (n L : ℕ) (A : ℝ) : ∃ m, Degree n L A m := by
  obtain ⟨m,h⟩ := exists_nat_ge (max A (max (2*(L:ℝ)*scale n+A) (2*(n:ℝ)+A)))
  rw [max_le_iff,max_le_iff] at h
  exact ⟨m,h.1,h.2.1,h.2.2⟩

theorem power_limit {x : ℕ} (hx : 0 < x)
    (law : Real.logb 2 (x:ℝ) ≤ (m:ℝ)*q) (room : 2^q ≤ N) :
    x ≤ N^m := by
  refine le_trans ?_ (Nat.pow_le_pow_left room m)
  have bound : (x:ℝ) ≤ ((2:ℝ)^q)^m := by
    apply (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (by positivity) (by positivity)).mp
    rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
    exact law
  exact_mod_cast bound

variable (g : Realized n q L ρ A)
namespace Realized
theorem dimensions (deg : Degree n L A m) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (room : 2^q ≤ N) :
    g.F.I ≤ N^m ∧ g.F.x ≤ N^m ∧ g.F.y ≤ N^m ∧ g.F.k ≤ N^m := by
  have x := g.valid.fits.nonempty.trans_le (le_min_iff.mp g.valid.fits.fits).1
  have y := g.valid.fits.nonempty.trans_le (le_min_iff.mp g.valid.fits.fits).2
  have sum := mul_le_mul_of_nonneg_right deg.sides (Nat.cast_nonneg (α:=ℝ) q)
  have xl := power_limit (m:=m) x (by
    linarith only [sum,(abs_le.mp g.valid.rows).2,
      mul_nonneg lo (show 0 ≤ (n:ℝ)*q by positivity)]) room
  have yl := power_limit (m:=m) y (by
    linarith only [sum,(abs_le.mp g.valid.cols).2,
      mul_le_mul_of_nonneg_right hi (show 0 ≤ (n:ℝ)*q by positivity)]) room
  refine ⟨power_limit g.valid.fits.copies ?_ room,xl,yl,
    (le_min_iff.mp g.valid.fits.fits).1.trans xl⟩
  linarith only [(abs_le.mp g.valid.copies).2,
    mul_le_mul_of_nonneg_right deg.copies (Nat.cast_nonneg (α:=ℝ) q)]

theorem volume (deg : Degree n L A m) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (room : 2^q ≤ N) :
    area g.F.I g.F.x g.F.y * factor A q ≤ (N:ℝ)^(4*m) := by
  obtain ⟨i,x,y,_⟩ := g.dimensions deg lo hi room
  have f : factor A q ≤ (N:ℝ)^m := by
    have c : factor m q = ((2:ℝ)^q)^m := by
      rw [factor,mul_comm,← Nat.cast_mul,Real.rpow_natCast,pow_mul]
    refine (raise_cost deg.size _).trans ?_
    rw [c]
    exact_mod_cast Nat.pow_le_pow_left room m
  unfold area
  have p : g.F.I*(g.F.x*g.F.y) ≤ N^m*(N^m*N^m) := Nat.mul_le_mul i (Nat.mul_le_mul x y)
  have h : (g.F.I:ℝ)*(g.F.x*(g.F.y:ℝ)) ≤ (N:ℝ)^m*((N:ℝ)^m*(N:ℝ)^m) := by exact_mod_cast p
  refine (mul_le_mul h f nonneg (by positivity)).trans_eq ?_
  rw [mul_comm 4 m, pow_mul]
  ring

theorem dictionary (deg : Degree n L A m) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (ha : 0 ≤ A) (hq : Φ n ≤ q) (room : 2^q ≤ N) :
    g.F.t ≤ N^(4*m) ∧ g.F.e ≤ N^(4*m) := by
  have vol := g.volume deg lo hi room
  have sv : savingFactor n q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity))
  have bound : extraFactor n q 0 A ≤ factor A q := by
    rw [extraFactor,wide_zero,ite_eq_left rfl]
    exact (mul_le_of_le_one_right nonneg sv).trans (grow ha hq)
  have t := g.valid.costs.terms.trans vol
  have e := g.valid.costs.extra.trans ((mul_le_mul_of_nonneg_left bound area_pos).trans vol)
  exact ⟨by exact_mod_cast t,by exact_mod_cast e⟩

/-- Lengths of the emitted signed addition programs. This charges the
input scatter and each addition/subtraction, including repeated calls. -/
theorem emitted (deg : Degree n L A m) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (ha : 0 ≤ A) (hq : Φ n ≤ q) (room : 2^q ≤ N)
    (hu : u ≤ N) (hv : v ≤ N) (fit : q ≤ u*v) :
    let G := (g.batch u v fit).1
    (Emit.lower G.first).gates.length ≤ N^(2+4*m) ∧
    (Emit.lower G.right).gates.length + (Emit.lower G.decode).gates.length ≤ N^(4*m) := by
  intro G
  obtain ⟨x,y,z,b,c⟩ := (g.batch u v fit).2
  rw [(Emit.lower_spec G.first x).1,(Emit.lower_spec G.right y).1,(Emit.lower_spec G.decode z).1]
  have vol := g.volume deg lo hi room
  change (G.first.cost:ℝ) ≤ (u:ℝ)*v*area g.F.I g.F.x g.F.y*wideFactor n q 0 A at b
  rw [wide_zero,mul_assoc] at b
  have ub := mul_le_mul_of_nonneg_left (grow ha hq) (area_pos (I:=g.F.I) (x:=g.F.x) (y:=g.F.y))
  have inp : (u:ℝ)*v ≤ (N:ℝ)^2 := by rw [sq];exact_mod_cast Nat.mul_le_mul hu hv
  have bill := b.trans (mul_le_mul inp (ub.trans vol) (mul_nonneg area_pos nonneg) (by positivity))
  rw [← pow_add] at bill
  exact ⟨by exact_mod_cast bill,by exact_mod_cast c.trans vol⟩

end Realized
end ThinMatmul.BudgetTransfer
