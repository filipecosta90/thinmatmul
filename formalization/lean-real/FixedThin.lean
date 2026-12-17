import FixedWidth
/-! Four charged calls on the same integer input dimensions and
three linear scans for conversion and centering. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4200
namespace ThinMatmul.WordRAM.Fixed
open PackedRam (width lanes rowOrder times matrix)
open PackedRam.Integer (bits bits_bound room recover magnitude center map_rows)
open Straight (Grid)
open Signed (coeff encodeInt)
variable {n m d e f a b c v H C h k W L D t : ℕ}

open Real Filter

def price (n m L : ℕ) := 4*L + 64*(n*n + n*m + n*m)

def Packed (src : Supplier) (D t J : ℕ) (β : ℝ) : Prop :=
  ∃ (C w : ℕ) (K : ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, 0 < m → (m:ℝ) ≤ (n:ℝ)^β → ∀ H : ℕ, 0 < H → H ≤ n^J →
      let h := measured n n
      let gen := src.last.backend
      let R := Monic.data_valid (legal n H)
      let W := 2^(w*h)
      ∃ L : ℕ, Space n (windowRatio 1) C h n n L w ∧
        (price n m L:ℝ) ≤ K*((n:ℝ)*n) ∧
        Last.Made gen.issue R W h C D t n m 1 L ∧
        gen.LastPaid R W h C D t n m src.data.bill 0 L ∧
        Computes n n m H (Last.contractBy gen.issue R W h C D t n m [1])

theorem quadratic {β : ℝ} {J : ℕ} {K : ℝ} (hn : 2 ≤ n) (hm : (m:ℝ) ≤ (n:ℝ)^β)
    (hβ : β < 1/2) (hh : 0 < H) (small : H ≤ n^J)
    (time : (L:ℝ) ≤ K*((n:ℝ)*n*logb 2 (volume (Monic.data (legal n H)))/logb 2 n)) :
    (price n m L:ℝ) ≤ (4*|K| * (4+2*J)+192)*((n:ℝ)*n) := by
  have pos : (1:ℝ) < n := by exact_mod_cast hn
  have mn : (m:ℝ) ≤ n := hm.trans ((rpow_le_rpow_of_exponent_le pos.le
    (show β ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
  have p := legal n H
  have big : (1:ℝ) < modulus n H := by exact_mod_cast p
  have lg := Real.logb_pos (by norm_num : (1:ℝ)<2) pos
  have quo : logb 2 (modulus n H) ≤ (4+2*J)*logb 2 n := by
    have z : (modulus n H:ℝ) ≤ (n:ℝ)^((4+2*J:ℕ):ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast measure hn hh small
    have q := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (show 0 < (modulus n H:ℝ) by linarith) z
    rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at q
    push_cast at q
    exact q
  rw [cardinality] at time
  have posq := Real.logb_pos (by norm_num : (1:ℝ)<2) big
  have a : (L:ℝ) ≤ |K| * ((n:ℝ)*n)*(4+2*J) := by
    calc
      _ ≤ |K| * ((n:ℝ)*n*logb 2 (modulus n H)/logb 2 n) :=
        time.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
      _ ≤ |K| * ((n:ℝ)*n*((4+2*J)*logb 2 n)/logb 2 n) := by gcongr
      _ = _ := by field_simp
  unfold price
  push_cast
  linarith [mul_le_mul_of_nonneg_left mn (Nat.cast_nonneg (α:=ℝ) n)]

theorem thin {β : ℝ} (lo : 0 ≤ β) (hi : β < 1/2) :
    ∃ (src : Supplier) (D t : ℕ), 0 < t ∧ src.Registered ∧
      ∀ J : ℕ, Packed src D t J β := by
  obtain ⟨src,D,t,ht,reg,all⟩ := both_charged lo hi
  refine ⟨src,D,t,ht,reg,?_⟩
  intro J
  obtain ⟨C,w,K,runs⟩ := (all ((4+2*J:ℕ):ℝ) (by positivity)).2
  refine ⟨C,w,4*|K| * (4+2*J)+192,?_⟩
  filter_upwards [runs,eventually_ge_atTop 2] with n run hn
  intro m hm sm H pos fit
  have width₀ : 0 < lengthBits 0 (Monic.data (legal n H)) := by
    rw [span]; unfold bits;omega
  have vol : (volume (Monic.data (legal n H)):ℝ) ≤ (n:ℝ)^((4+2*J:ℕ):ℝ) := by
    rw [cardinality,Real.rpow_natCast]
    exact_mod_cast measure hn pos fit
  obtain ⟨L,space,cost,run₀,debit⟩ :=
    (run m hm sm).2 _ _ (Monic.data_valid (legal n H)) width₀ vol
  refine ⟨L,space,quadratic hn sm hi pos fit cost,run₀,debit,?_⟩
  apply exact_product
  exact via_modulus (run₀.2 (coeff (legal n H))) (single (by omega) pos)

end ThinMatmul.WordRAM.Fixed
