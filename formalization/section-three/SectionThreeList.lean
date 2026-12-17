import SectionThreeCharge
import SectionThreeScans
import SectionThreeBounds
import SectionThreePrepared

/-! Lemma 3.2 in polynomial coordinates. The powers b^d, k^d and
(b^2)^d index the two sides, the width and the first entries. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ThinMatmul.SectionThree
open Polynomial Finset SharedScan Filter Real
noncomputable section
variable {K : Type} [Field K] {b k d m R H g q D : ℕ} {η ε L c W : ℝ}

/-- The formula is an actual expansion, with one bank common to all
words. The certificates for the two dense transforms count scalar
operations, and the certificate for the shared scans includes readback. -/
structure Short (K : Type) [Field K] (b k R H d g q : ℕ) (L η c W : ℝ) where
  power : Powered K b k R H
  formula : Expansion power d g q
  width : L^(1/2-η) ≤ (k:ℝ)^d ∧ k^d ≤ b^d ∧ (b:ℝ)^d ≤ L
  fits : b*k ≤ R
  positive : 0 < b*k
  ports : ((64*(R+1)*(H+1)^3 * (d+1)^3 * total R (b^2) d g q:ℕ):ℝ) ≤ ((b^2:ℕ):ℝ)^d*L^η
  hd : 0 < d
  hm : 0 < b^2
  batch : (d:ℝ) ≤ logb 2 L
  source : ∀ w, ∀ e ∈ formula.support w,
    (∀ x, formula.bank.read g e x = x e.2.2.2) ∨ e ∈ rows R (b^2) d g q
  extra : (extras R (b^2) d g q H:ℝ) + 1 ≤ ((b^2:ℕ):ℝ)^d*L^(-c)
  scans : Scans formula.bank hd hm g q W
  terms : (formula.terms:ℝ) ≤ ((b^2:ℕ):ℝ)^d*L^η
  work : (formula.work:ℝ) ≤ ((b^2:ℕ):ℝ)^d*L^η

theorem list_from_seed (lo : 0 < η) (hi : η < 1/2) (he : ε = η/16)
    (hb : 2 ≤ b) (large : 8 ≤ (b:ℝ)^ε) (low : (b:ℝ)^(1/2-ε) ≤ k) (kb : k ≤ b)
    (enough : b^2 ≤ R) (small : (R:ℝ) ≤ (1+ε)*(b:ℝ)^2)
    (seed : ∀ (K : Type) [Field K], Border.SeedTerms K b k R D) :
    ∃ (q : ℕ) (c W : ℝ), 0 < c ∧ 0 < W ∧
      ∀ᶠ d : ℕ in atTop, ∀ L : ℝ, 1 ≤ L → (b:ℝ)^d ≤ L → L < (b:ℝ)^(d+1) →
      ∀ (K : Type) [Field K],
        Nonempty (Short K b k R (basisBound R (b^2) D) d ⌊ε*d⌋₊ q L η c W) := by
  let H := basisBound R (b^2) D
  have bp : 0 < b := by omega
  have mp : 0 < b^2 := by positivity
  have hn : b*k ≤ R := (Nat.mul_le_mul_left b kb).trans (by rwa [← sq])
  have hr : (R:ℝ) ≤ (1+ε)*(b^2:ℕ) := by rw [Nat.cast_pow]; exact small
  have ep : 0 < ε := by linarith
  obtain ⟨q,groups⟩ := bounded_groups ep
  obtain ⟨ρ,a,W,hp,hs,ha,hw,scans⟩ := scan_budget mp (half_pos ep) R q H
  obtain ⟨c,hc,save⟩ := savings hb rfl hp hs ha
  have cost := absorb hb lo hi he rfl hr large q 3 (Nat.cast_nonneg (α:=ℝ) (overhead R H))
  have ports := absorb hb lo hi he rfl hr large q 3 (Nat.cast_nonneg (α:=ℝ) (64*(R+1)*(H+1)^3))
  have kp : 0 < k := Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) low)
  refine ⟨q,c,W,hc,hw,?_⟩
  filter_upwards [groups,save,cost,ports,width_bound hb lo hi he low,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (2/ε)),
    eventually_gt_atTop (0:ℕ)] with d groups save cost ports width many hd
  intro L one ll lu K inst
  let g := ⌊ε*d⌋₊
  have cutoff : ε/2*d ≤ (g:ℝ) := by
    have t := (div_le_iff₀ ep).mp many
    have near := Nat.lt_floor_add_one (ε*d)
    unfold g
    linarith
  obtain ⟨extra,read⟩ := scans d g hd cutoff
  obtain ⟨p⟩ := seed_power (seed K)
  obtain ⟨E⟩ := p.expand bp enough hr groups
  have pay : (↑(max E.terms E.work):ℝ) ≤ ((b^2:ℕ):ℝ)^d*L^η := by
    refine (Nat.cast_le.mpr (E.charge bp hn)).trans ?_
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    exact cost L ll _ rfl
  rw [Nat.cast_max] at pay
  refine ⟨⟨p,E,⟨width L one lu,Nat.pow_le_pow_left kb _,ll⟩,hn,Nat.mul_pos bp kp,?_,hd,mp,?_,
    fun w e h => E.bank.access e (E.allowed w e h),
    (add_le_add_left extra _).trans (save L one lu),read K E.bank,
    (max_le_iff.mp pay).1,(max_le_iff.mp pay).2⟩⟩
  · rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    exact ports L ll _ rfl
  rw [le_logb_iff_rpow_le (by norm_num) (by linarith : 0 < L),rpow_natCast]
  exact (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb : (2:ℝ) ≤ b) _).trans ll

end
end ThinMatmul.SectionThree
