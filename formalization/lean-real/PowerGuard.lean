import TraceComplete
import TiltCascade

/-! The power guard is placed before reading a table. It keeps the
degree independent of n, even for candidates ultimately discarded. -/
namespace ThinMatmul.Cascade.Compile.Guarded
open ShortListScale BudgetTransfer Straight
open Filter
variable {n q N D L u v : ℕ} {A ρ : ℝ}

theorem scales : ∃ k : ℝ, 0 ≤ k ∧ ∀ n : ℕ, 0 < n → scale n ≤ k*n := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (eventually_scale (C:=1) le_rfl)
  let K := ∑ i ∈ Finset.range B, scale i
  have nn (i : ℕ) : 0 ≤ scale i := by unfold scale;positivity
  have pos : 0 ≤ K := Finset.sum_nonneg fun i _ => nn i
  refine ⟨1+K,by positivity,?_⟩
  intro n hn
  have up : (1:ℝ) ≤ n := by exact_mod_cast hn
  by_cases big : B ≤ n
  · have e := (hB n big).small_scale
    nlinarith
  have e : scale n ≤ K := Finset.single_le_sum (fun i _ => nn i) (Finset.mem_range.mpr (by omega))
  nlinarith

theorem universal_degree (L : ℕ) (A : ℝ) :
    ∃ D : ℕ, ∀ n : ℕ, 0 < n → Degree n L A (D*n) := by
  obtain ⟨k,hk,le⟩ := scales
  obtain ⟨D,hD⟩ := exists_nat_ge (2*L*k + 2 + |A|)
  refine ⟨D,fun n hn => ?_⟩
  have high := mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg n)
  have ha : A ≤ |A| * n := (le_abs_self A).trans
    (le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast hn))
  have more := mul_le_mul_of_nonneg_left (le n hn) (by positivity : 0 ≤ 2*(L:ℝ))
  have nn : 0 ≤ 2*L*k*n := by positivity
  constructor <;> rw [Nat.cast_mul] <;> linarith

theorem contract {a j : ℕ} (room : 2^(n*q) ≤ N) (h : a ≤ (2^q)^(j*n)) :
    a ≤ N^j := by
  refine h.trans (le_trans ?_ (Nat.pow_le_pow_left room j))
  rw [mul_comm j n,pow_mul (2^q),← pow_mul (2:ℕ) q n,mul_comm q n]

theorem bounded (g : Realized n q L ρ A) (deg : Degree n L A (D*n))
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (pos : 0 ≤ A) (large : Φ n ≤ q)
    (room : 2^(n*q) ≤ N) (hu : u ≤ N) (hv : v ≤ N) (fit : q ≤ u*v) :
    g.F.I ≤ limit D N ∧ Small g u v D N fit := by
  have hp : 0 < N := (Nat.two_pow_pos _).trans_le room
  have high : N ≤ limit D N := Nat.le_self_pow (by omega) _
  have a : N^D ≤ limit D N := Nat.pow_le_pow_right hp (by omega)
  have b : N^(4*D) ≤ limit D N := Nat.pow_le_pow_right hp (by omega)
  obtain ⟨i,x,y,k⟩ := g.dimensions deg lo hi (N:=2^q) le_rfl
  obtain ⟨t,e⟩ := g.dictionary deg lo hi pos large (N:=2^q) le_rfl
  have vol := g.volume deg lo hi (N:=2^q) le_rfl
  rw [← mul_assoc] at t e
  have cut : (2^q)^(4*(D*n)) ≤ N^(4*D) := contract room (by rw [mul_assoc])
  have cut' : ((↑(2^q : ℕ):ℝ))^(4*(D*n)) ≤ (N:ℝ)^(4*D) := by exact_mod_cast cut
  have bound := vol.trans cut'
  let G := (g.batch u v fit).1
  obtain ⟨_,_,_,first,rest⟩ := (g.batch u v fit).2
  change (G.first.cost:ℝ) ≤ (u:ℝ)*v*area g.F.I g.F.x g.F.y*wideFactor n q 0 A at first
  rw [wide_zero,mul_assoc] at first
  have up := mul_le_mul_of_nonneg_left (grow pos large) (area_pos (I:=g.F.I) (x:=g.F.x) (y:=g.F.y))
  have inp : (u:ℝ)*v ≤ (N:ℝ)^2 := by rw [sq];exact_mod_cast Nat.mul_le_mul hu hv
  have charge := first.trans (mul_le_mul inp (up.trans bound)
    (mul_nonneg area_pos nonneg) (by positivity))
  rw [← pow_add] at charge
  have cost : G.right.cost + G.decode.cost ≤ N^(4*D) := by exact_mod_cast rest.trans bound
  refine ⟨(contract room i).trans a,hp.trans_le high,⟨hu.trans high,hv.trans high⟩,
    ⟨(contract room x).trans a,(contract room y).trans a,(contract room k).trans a⟩,
    ⟨(contract room e).trans b,(contract room t).trans b⟩,?_,
    (Nat.le_add_right ..).trans (cost.trans b),(Nat.le_add_left ..).trans (cost.trans b)⟩
  unfold limit
  exact_mod_cast charge

end ThinMatmul.Cascade.Compile.Guarded
