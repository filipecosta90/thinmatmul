import SectionThreeTile

/-! Theorem 1.1 at a fixed N from the output of Lemma 3.2.
The panel sides exceed N^δ. The parameter T pays simultaneously
for side rounding, extra keys and incomplete panels. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500
namespace ThinMatmul.SectionThree
open GroupedRect OneGrid ShortGrouping Real
noncomputable section
universe u
variable {K : Type u} [Field K] {N : ℕ} {δ η β c ξ W L : ℝ}

set_option exponentiation.threshold 262144 in
theorem from_list (list : OneGrid.Available K L η c W)
    (hN : 1 ≤ (N:ℝ)) (hδ : 0 < δ) (small : δ ≤ 1/2) (hβ : β = 1/2-δ)
    (hη : η = δ/1048576) (hc : 0 < c) (hw : 0 < W) (hξ : ξ = min ((1-δ)*c) η)
    (base : L = (N:ℝ)^(1-δ)) (large : 26 ≤ (N:ℝ)^η)
    (arrays : logb 2 L ≤ (N:ℝ)^δ) :
    ∃ P : BlockProgram K N N ⌊(N:ℝ)^β⌋₊, P.Correct ∧
      P.work ≤ (2400000000008+16*⌈W⌉₊)*N^2 ∧
      (P.products:ℝ) ≤ (N:ℝ)^2*(1+766*(N:ℝ)^(-ξ)) := by
  obtain ⟨B,a,b,k,e,Q,G,z⟩ := list
  let T := ⌊(N:ℝ)^ξ⌋₊
  let E := ⌈L^η⌉₊
  let U := chunks N (min a B)
  let V := chunks N (min b B)
  have np : (0:ℝ) < N := by linarith
  have hη' : 0 < η := by linarith
  have lp : 0 < L := by rw [base]; positivity
  have pos : 0 < ξ := by rw [hξ]; exact lt_min (mul_pos (by linarith) hc) hη'
  have hT : 0 < T := Nat.le_floor (by simpa using Real.one_le_rpow hN pos.le)
  have hE : 0 < E := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos lp _)
  have tη : (T:ℝ) ≤ (N:ℝ)^η := (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^ξ)).trans
    (Real.rpow_le_rpow_of_exponent_le hN (by rw [hξ]; exact min_le_right _ _))
  have tδ : (T:ℝ) ≤ (N:ℝ)^δ :=
    tη.trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
  have tc : (T:ℝ) ≤ L^c := by
    rw [base,← Real.rpow_mul np.le]
    exact (Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hN (by rw [hξ]; exact min_le_left _ _))
  obtain ⟨width,kB,low⟩ := z.size
  have kpos : (0:ℝ) < k := lt_of_lt_of_le (by positivity) width
  have hB := lt_of_lt_of_le (show 0 < k by exact_mod_cast kpos) kB
  have hb : 0 < b := Nat.pos_of_ne_zero fun eq => by
    have h := z.inner
    rw [eq,mul_zero] at h
    omega
  have hU₀ := lt_min z.rows hB
  have hV₀ := lt_min hb hB
  obtain ⟨left,hU⟩ := block_size hU₀ ((Nat.cast_le.mpr (min_le_right ..)).trans low) hδ hN base tδ
  obtain ⟨right,hV⟩ := block_size hV₀ ((Nat.cast_le.mpr (min_le_right ..)).trans low) hδ hN base tδ
  have lean : L^η ≤ (N:ℝ)^η :=
    Real.rpow_le_rpow lp.le (by
      rw [base]
      exact (Real.rpow_le_rpow_of_exponent_le hN (by linarith : 1-δ ≤ 1)).trans
        (Real.rpow_one _).le) hη'.le
  have tk : (T:ℝ)*L^η ≤ k := by
    apply (mul_le_mul tη lean (by positivity) (by positivity)).trans
    apply le_trans _ width
    rw [base,← Real.rpow_mul np.le,← Real.rpow_add np]
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith [mul_nonneg hδ.le hη'.le]
  have high : (E:ℝ) ≤ (N:ℝ)^η + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ L^η)).le.trans (by linarith)
  have big := panel_room hN hη large high tη
  have room : (13*E*T)^262144 ≤ min U V := by
    apply le_min
    · exact_mod_cast big.trans hU
    · exact_mod_cast big.trans hV
  have many : logb 2 L ≤ (U:ℝ)*V := (arrays.trans hU).trans
    (le_mul_of_one_le_right (by positivity) ((Real.one_le_rpow hN hδ.le).trans hV))
  have wide : ⌊(N:ℝ)^β⌋₊ ≤ k := by
    apply Nat.floor_le_of_le
    apply le_trans _ width
    rw [base,← Real.rpow_mul np.le]
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith [mul_nonneg hδ.le hη'.le]
  obtain ⟨extra,terms,C,first,vector⟩ := tile_costs z hB lp hw tc (coverage z hB) tk many
  obtain ⟨P,ok,bill,work⟩ := panels z.valid z.entries hU₀ hV₀ (min_le_left ..) (min_le_left ..)
    hT hE left right rfl rfl wide extra terms room C first vector
  refine ⟨P,ok,?_,price hN pos bill rfl⟩
  rwa [sq,mul_comm]

end
end ThinMatmul.SectionThree
