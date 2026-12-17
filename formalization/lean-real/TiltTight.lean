import TiltVolume
import TiltFirst

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale
variable {M n q u v D N L : ℕ} {ρ A : ℝ}

structure Small (g : Tilting n q M L ρ A) (u v D N : ℕ) (fit : q ≤ u*v) : Prop where
  positive : 1 ≤ limit D N
  panel : u ≤ limit D N ∧ v ≤ limit D N
  sizes : g.F.x ≤ limit D N ∧ g.F.y ≤ limit D N ∧ g.F.k ≤ limit D N
  terms : g.F.e ≤ limit D N ∧ g.F.t ≤ limit D N
  cost : (g.batch u v fit).val.first.cost ≤ limit D N ∧
      (g.batch u v fit).val.right.cost ≤ limit D N ∧
      (g.batch u v fit).val.decode.cost ≤ limit D N


theorem bounded (g : Tilting n q M L ρ A) (deg : Degree n L (2+2*A) (D*n))
    (hn : 0<n) (hm : M^2 ≤ n) (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (pos : 0 ≤ A) (large : Φ n ≤ q)
    (room : 2^(n*q) ≤ N) (hu : u ≤ N) (hv : v ≤ N) (fit : q ≤ u*v) :
    g.F.I ≤ limit D N ∧ Small g u v D N fit := by
  have hp : 0 < N := (Nat.two_pow_pos _).trans_le room
  have high : N ≤ limit D N := Nat.le_self_pow (by omega) _
  have a : N^D ≤ limit D N := Nat.pow_le_pow_right hp (by omega)
  have b : N^(4*D) ≤ limit D N := Nat.pow_le_pow_right hp (by omega)
  obtain ⟨i,x,y,k⟩ := g.dimensions (deg.reduce (by linarith)) lo hi (N:=2^q) le_rfl
  have vol := g.volume deg pos lo hi (N:=2^q) le_rfl
  have up := Tilting.wide_le hn hm pos large
  have extra : extraFactor n q M A ≤ factor (2+2*A) q := by
    unfold extraFactor
    refine le_trans (mul_le_of_le_one_right (by unfold wideFactor;positivity) ?_) up
    split
    · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity))
    · exact le_rfl
  have e : g.F.e ≤ (2^q)^(4*(D*n)) := by
    exact_mod_cast g.valid.costs.extra.trans ((mul_le_mul_of_nonneg_left extra area_pos).trans vol)
  have small := raise_cost (by linarith : A ≤ 2+2*A) q
  have t : g.F.t ≤ (2^q)^(4*(D*n)) := by
    exact_mod_cast g.valid.costs.terms.trans ((mul_le_mul_of_nonneg_left small area_pos).trans vol)
  rw [← mul_assoc] at t e
  have cut : (2^q)^(4*(D*n)) ≤ N^(4*D) := contract room (by rw [mul_assoc])
  have cut' : ((↑(2^q : ℕ):ℝ))^(4*(D*n)) ≤ (N:ℝ)^(4*D) := by exact_mod_cast cut
  have bound := vol.trans cut'
  let G := (g.batch u v fit).1
  obtain ⟨_,_,_,first,rest⟩ := (g.batch u v fit).2
  change (G.first.cost:ℝ) ≤ (u:ℝ)*v*area g.F.I g.F.x g.F.y*wideFactor n q M A at first
  rw [mul_assoc] at first
  have w := mul_le_mul_of_nonneg_left up (area_pos (I:=g.F.I) (x:=g.F.x) (y:=g.F.y))
  have inp : (u:ℝ)*v ≤ (N:ℝ)^2 := by rw [sq];exact_mod_cast Nat.mul_le_mul hu hv
  have charge := first.trans (mul_le_mul inp (w.trans bound)
    (mul_nonneg area_pos (by unfold wideFactor; positivity)) (by positivity))
  rw [← pow_add] at charge
  have cost : G.right.cost + G.decode.cost ≤ N^(4*D) := by exact_mod_cast rest.trans ((mul_le_mul_of_nonneg_left small area_pos).trans bound)
  refine ⟨(contract room i).trans a,hp.trans_le high,⟨hu.trans high,hv.trans high⟩,
    ⟨(contract room x).trans a,(contract room y).trans a,(contract room k).trans a⟩,
    ⟨(contract room e).trans b,(contract room t).trans b⟩,?_,
    (Nat.le_add_right ..).trans (cost.trans b),(Nat.le_add_left ..).trans (cost.trans b)⟩
  unfold limit
  exact_mod_cast charge

end ThinMatmul.Cascade.Compile.Guarded.First
