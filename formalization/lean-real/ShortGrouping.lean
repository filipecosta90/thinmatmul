import ShortListScale
import GroupedWidth
import ThinMatmul.ShortGridSquare

/-!
# Fixed widths via the short list and narrow panels

For δ = 1/2 − β use η = δ/(4·262144). The integral parameter T is
the saving in products and E bounds the costs of the vector maps
relative to the number of entries. The factors 13 and 383 come from
the finite panel estimate. Only the eventual lower bound on N absorbs
the rounding of E and the constant 13.
-/
namespace ThinMatmul.ShortGrouping
open Real Filter ShortListScale
open GroupedRect (BlockProgram)
open GroupedWidth (Program)
universe u
noncomputable section
variable {N b p E T : ℕ} {δ η β c ξ W X L : ℝ}

def chunks (N b : ℕ) := (N+b-1)/b

theorem rounded_side (hb : 0 < b) (h : 1 ≤ X) (bound : (b:ℝ)*X ≤ N) :
    X ≤ chunks N b := by
  have le : b*1 ≤ N := by
    have a : (b:ℝ) ≤ N := (le_mul_of_one_le_right (by positivity) h).trans bound
    rw [mul_one]
    exact_mod_cast a
  have high : (N:ℝ) ≤ (b:ℝ)*chunks N b := by
    unfold chunks
    exact_mod_cast (GroupingCost.round_up hb le).1
  exact le_of_mul_le_mul_left (bound.trans high) (by positivity : (0:ℝ) < b)

theorem grid_side {I y : ℕ} (hi : 0 < I) (hy : 0 < y)
    (h : √(I:ℝ)*y ≤ L) (hX : 1 ≤ X) (mul : L*X = N) (cap : (T:ℝ) ≤ X) :
    Nat.sqrt I*y*T ≤ N ∧ X ≤ chunks N (Nat.sqrt I*y) := by
  have low : (Nat.sqrt I:ℝ) ≤ √(I:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le I
  have side : ((Nat.sqrt I*y:ℕ):ℝ) ≤ L := by
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right low (Nat.cast_nonneg _)).trans h
  have bound : ((Nat.sqrt I*y:ℕ):ℝ)*X ≤ N :=
    (mul_le_mul_of_nonneg_right side (by linarith)).trans mul.le
  refine ⟨?_,rounded_side (Nat.mul_pos (Nat.sqrt_pos.mpr hi) hy) hX bound⟩
  have le := (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (Nat.sqrt I*y))).trans bound
  exact_mod_cast le

theorem panel_room (hN : 1 ≤ X) (hη : η = δ/1048576) (large : 26 ≤ X^η)
    (he : (E:ℝ) ≤ X^η + 1) (ht : (T:ℝ) ≤ X^η) :
    ((13*E*T:ℕ):ℝ)^262144 ≤ X^δ := by
  have charge : ((13*E*T:ℕ):ℝ) ≤ (X^η)^4 := by
    push_cast
    have t : 13*(E:ℝ) ≤ 26*X^η := by linarith
    calc
      _ ≤ (26*X^η)*X^η := mul_le_mul t ht (Nat.cast_nonneg _) (by linarith)
      _ = 26*(X^η)^2 := by ring
      _ ≤ (X^η)^2*(X^η)^2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = _ := by ring
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) charge 262144).trans
  rw [← pow_mul,← Real.rpow_mul_natCast (by linarith : 0 ≤ X)]
  apply Real.rpow_le_rpow_of_exponent_le hN
  push_cast
  linarith

theorem price (hN : 1 ≤ (N:ℝ)) (pos : 0 < ξ) (price : p*T ≤ N*N*(T+383))
    (eq : T = ⌊(N:ℝ)^ξ⌋₊) :
    (p:ℝ) ≤ (N:ℝ)^2*(1+766*(N:ℝ)^(-ξ)) := by
  have one : 1 ≤ T := by
    rw [eq]
    exact Nat.le_floor (by simpa using Real.one_le_rpow hN pos.le)
  have t : (1:ℝ) ≤ T := by exact_mod_cast one
  have tp : (0:ℝ) < T := by linarith
  have y : (N:ℝ)^ξ < T+1 := by rw [eq]; exact Nat.lt_floor_add_one _
  have np : (0:ℝ) < N := by linarith
  have gain : (383:ℝ) ≤ 766*(N:ℝ)^(-ξ)*T := by
    rw [Real.rpow_neg (by positivity),mul_right_comm,← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos np ξ)).mpr
    linarith
  have bill : (p:ℝ)*T ≤ (N:ℝ)^2*(T+383) := by rw [sq]; exact_mod_cast price
  apply le_of_mul_le_mul_right _ tp
  rw [mul_assoc,add_mul,one_mul]
  exact bill.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))

theorem small_extras {e m : ℕ} (h : (e:ℝ) ≤ m*L^(-c)) (hL : 0 < L)
    (ht : (T:ℝ) ≤ L^c) : e*T ≤ m := by
  have h' : (e:ℝ)*L^c ≤ m := by
    rw [Real.rpow_neg hL.le,← div_eq_mul_inv] at h
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).mp h
  have bound := (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg e)).trans h'
  exact_mod_cast bound


private theorem rounded_cost {a m : ℕ} (h : (a:ℝ) ≤ m*X) : a ≤ m*⌈X⌉₊ := by
  have bound := h.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil X) (Nat.cast_nonneg m))
  exact_mod_cast bound

set_option exponentiation.threshold 262144 in
/-- The finite program. The only assumptions besides the list itself
are room for the constant 13 and enough positions to evaluate the
lists together. -/
theorem grouped (K : Type u) [Field K] {F : Formula}
    (hN : 1 ≤ (N:ℝ)) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hβ : β = 1/2-δ)
    (hη : η = δ/1048576) (hc : 0 < c) (hξ : ξ = min ((1-δ)*c) η)
    (base : L = (N:ℝ)^(1-δ)) (large : 26 ≤ (N:ℝ)^η)
    (arrays : logb 2 L ≤ (N:ℝ)^δ) (list : Short.{u} η L c W F) :
    ∃ p : BlockProgram K N N ⌊(N:ℝ)^β⌋₊, p.Correct ∧
      p.work ≤ (2400000000008+16*⌈W⌉₊)*N^2 ∧
      (p.products:ℝ) ≤ (N:ℝ)^2*(1+766*(N:ℝ)^(-ξ)) := by
  let T := ⌊(N:ℝ)^ξ⌋₊
  let E := ⌈L^η⌉₊
  let b := Nat.sqrt F.I*F.x
  let a := Nat.sqrt F.I*F.y
  let U := chunks N b
  let V := chunks N a
  have np : (0:ℝ) < N := by linarith
  have hη' : 0 < η := by linarith
  have lp : 1 ≤ L := base.symm ▸ Real.one_le_rpow hN (by linarith : 0 ≤ 1-δ)
  have pos : 0 < ξ := by
    rw [hξ]
    exact lt_min (mul_pos (by linarith) hc) hη'
  have hp : 0 < T := Nat.le_floor (by simpa using Real.one_le_rpow hN pos.le)
  have hx : 0 < E := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)
  have tη : (T:ℝ) ≤ (N:ℝ)^η := (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^ξ)).trans
    (Real.rpow_le_rpow_of_exponent_le hN (by rw [hξ]; exact min_le_right _ _))
  have tδ : (T:ℝ) ≤ (N:ℝ)^δ :=
    tη.trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
  have tc : (T:ℝ) ≤ L^c := by
    rw [base,← Real.rpow_mul np.le]
    exact (Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hN (by rw [hξ]; exact min_le_left _ _))
  have scale : L*(N:ℝ)^δ = N := by
    rw [base,← Real.rpow_add np,sub_add_cancel,Real.rpow_one]
  have side : 1 ≤ (N:ℝ)^δ := Real.one_le_rpow hN hδ.le
  have fit := le_min_iff.mp list.fits
  have row := lt_of_lt_of_le list.nonempty fit.1
  have col := lt_of_lt_of_le list.nonempty fit.2
  obtain ⟨left,hU⟩ := grid_side list.copies row list.rows side scale tδ
  obtain ⟨right,hV⟩ := grid_side list.copies col list.cols side scale tδ
  have high : (E:ℝ) ≤ (N:ℝ)^η + 1 := by
    have h := Real.rpow_le_rpow
      (show 0 ≤ L by linarith)
      (show L ≤ (N:ℝ) by
        rw [base]
        exact (Real.rpow_le_rpow_of_exponent_le hN (by linarith : 1-δ ≤ 1)).trans
          (Real.rpow_one _).le) hη'.le
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ L^η)).le.trans (by linarith)
  have big := panel_room hN hη large high tη
  have fitUV : (13*E*T)^262144 ≤ min U V := by
    apply le_min
    · exact_mod_cast big.trans hU
    · exact_mod_cast big.trans hV
  have many : logb 2 L ≤ (U:ℝ)*V := (arrays.trans hU).trans
    (le_mul_of_one_le_right (by positivity) (side.trans hV))
  obtain ⟨G,first,vector⟩ := list.maps K U V many
  have first' : G.first.cost ≤ U*V*(F.I*(F.x*F.y))*⌈W⌉₊ := by
    have h := first.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil W) (by positivity))
    unfold Formula.m at h
    rw [Nat.mul_assoc F.I] at h
    exact_mod_cast h
  have vec : G.right.cost+G.decode.cost ≤ F.I*(F.x*F.y)*E := by
    rw [← Nat.mul_assoc F.I]
    exact rounded_cost (by rw [Nat.cast_add]; exact vector)
  have terms : F.t ≤ F.I*(F.x*F.y)*E := by
    rw [← Nat.mul_assoc F.I]
    exact rounded_cost list.products
  have extra : F.e*T ≤ F.I*(F.x*F.y) := by
    rw [← Nat.mul_assoc F.I]
    exact small_extras list.extras (by linarith) tc
  have wide : ⌊(N:ℝ)^β⌋₊ ≤ F.k := by
    apply Nat.floor_le_of_le
    apply le_trans _ list.width
    rw [base,← Real.rpow_mul np.le]
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith [mul_nonneg hδ.le hη'.le]
  obtain ⟨p,ok,_,_,bill,work⟩ := ShortGrid.square (F.reduce K) (IntegralList.integers K)
    (list.valid K) list.copies row col fit.1 fit.2 rfl hp hx extra terms left right
    rfl rfl fitUV G (le_trans (Nat.le_add_right ..) vec) (le_trans (Nat.le_add_left ..) vec)
    first' wide
  refine ⟨p,ok,?_,price hN pos bill rfl⟩
  rwa [sq,mul_comm]


theorem enough_arrays (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, logb 2 (X^(1-δ)) ≤ X^δ := by
  have logpos : 0 < log 2 := Real.log_pos (by norm_num)
  have h := (isLittleO_log_rpow_atTop hδ).bound logpos
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with X bound high
  have p : 0 < X := by linarith
  have le : X^(1-δ) ≤ X := (Real.rpow_le_rpow_of_exponent_le high
    (by linarith : 1-δ ≤ 1)).trans (Real.rpow_one _).le
  apply (Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) le).trans
  rw [Real.logb,div_le_iff₀ logpos,mul_comm]
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg p.le δ)] at bound
  exact (le_abs_self _).trans bound

/-- The constants and the threshold in N are chosen before the field. -/
theorem large_width (integral : IntegralBudgets) (h₀ : 0 ≤ β) (hβ : β < 1/2) :
    ∃ (ξ : ℝ) (C : ℕ), 0 < ξ ∧ ∀ᶠ N : ℕ in atTop, ∀ (K : Type u) [Field K],
      ∃ p : BlockProgram K N N ⌊(N:ℝ)^β⌋₊, p.Correct ∧ p.work ≤ C*N^2 ∧
        (p.products:ℝ) ≤ (N:ℝ)^2*(1+766*(N:ℝ)^(-ξ)) := by
  let δ := 1/2-β
  let η := δ/1048576
  have hδ : 0 < δ := sub_pos.mpr hβ
  have small : δ ≤ 1/2 := sub_le_self _ h₀
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨c,W,hc,_,lists⟩ := short_list.{u} integral hη (by unfold η; linarith)
  have to_real := tendsto_natCast_atTop_atTop (R := ℝ)
  have large := (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop (26:ℝ))
  have base := (tendsto_rpow_atTop (by linarith : 0 < 1-δ)).eventually lists
  refine ⟨min ((1-δ)*c) η,2400000000008+16*⌈W⌉₊,
    lt_min (mul_pos (by linarith) hc) hη,?_⟩
  filter_upwards [to_real.eventually base,to_real.eventually large,
    to_real.eventually (enough_arrays hδ),to_real.eventually (eventually_ge_atTop (1:ℝ))]
    with N forms high arrays one
  obtain ⟨F,ok⟩ := forms
  intro K _
  exact grouped K one hδ small (by unfold δ; ring) rfl hc rfl rfl high arrays ok

/-- Theorem 1.1 by the Section 3 route. The sole construction
hypothesis is the symmetric, untilted part of the integral lemma. -/
theorem fixed_width (integral : IntegralBudgets) (h₀ : 0 ≤ β) (hβ : β < 1/2) :
    ∃ (ξ : ℝ) (W R : ℕ), 0 < ξ ∧ ∀ (K : Type u) [Field K] (N : ℕ), 2 ≤ N →
      ∃ p : Program K N ⌊(N:ℝ)^β⌋₊, p.Correct ∧ p.work ≤ W*N^2 ∧
        (p.products:ℝ) ≤ (N:ℝ)^2*(1+R*(N:ℝ)^(-ξ)) := by
  obtain ⟨s,C,hs,high⟩ := large_width.{u} integral h₀ hβ
  obtain ⟨M,hM⟩ := eventually_atTop.mp high
  let W := max C (2*M)
  let R := ⌈max 766 ((M:ℝ)^(1+s))⌉₊
  have bound : max 766 ((M:ℝ)^(1+s)) ≤ (R:ℝ) := Nat.le_ceil _
  refine ⟨s,W,R,hs,?_⟩
  intro K _ N hN
  have one : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  by_cases big : M ≤ N
  · obtain ⟨p,ok,cost,prod⟩ := hM N big K
    have fit : ⌊(N:ℝ)^β⌋₊ ≤ ⌊(N:ℝ)^β⌋₊ := le_rfl
    refine ⟨.crop fit p,Program.crop_correct fit p ok,?_,?_⟩
    · exact cost.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
    · exact prod.trans (mul_le_mul_of_nonneg_left (by
        have le : (766:ℝ) ≤ R := (le_max_left _ _).trans bound
        exact add_le_add_right (mul_le_mul_of_nonneg_right le (by positivity)) _) (sq_nonneg _))
  · have fit : ⌊(N:ℝ)^β⌋₊ ≤ N := Nat.floor_le_of_le
      ((Real.rpow_le_rpow_of_exponent_le one (by linarith : β ≤ 1)).trans
        (Real.rpow_one _).le)
    have small : (N:ℝ) ≤ M := by exact_mod_cast (show N ≤ M by omega)
    have work : 2*(M:ℝ) ≤ W := by exact_mod_cast (show 2*M ≤ W from le_max_right _ _)
    obtain ⟨hw,hp⟩ := GroupedWidth.direct_cost (K := K) hN fit small work
      ((le_max_right _ _).trans bound) hs
    exact ⟨.direct,Program.direct_correct,by exact_mod_cast hw,hp⟩

end
end ThinMatmul.ShortGrouping
