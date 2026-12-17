import SectionThreePanels

/-! Undo the tiling used to present the square list in Lemma 3.2.
A rectangular tile can be used directly on the large matrix. This avoids
paying for the square's two partially filled edges at every scale. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ThinMatmul.SectionThree
open GroupedRect OneGrid FiniteFormula ShortGrouping Real
noncomputable section
universe u
variable {K : Type u} [Field K] {N a b k u v e m T E B : ℕ} {Q : Type}
  {G : Plan K a b k e Q} {δ η β c ξ W L : ℝ}

theorem unit_cost {A : ℕ} {x : ℝ} (hB : 0 < B) (cover : B^2 ≤ A * (a*b))
    (hx : 0 ≤ x) (h : (A:ℝ)*m ≤ (B:ℝ)^2*x) :
    (m:ℝ) ≤ (↑(a*b:ℕ):ℝ)*x := by
  have volume : (B:ℝ)^2 ≤ (A:ℝ)*(↑(a*b:ℕ):ℝ) := by exact_mod_cast cover
  have pos : 0 < A := Nat.pos_of_ne_zero fun z => by
    rw [z,zero_mul] at cover
    exact (not_lt.mpr cover) (by positivity)
  apply le_of_mul_le_mul_left _ (by exact_mod_cast pos : 0 < (A:ℝ))
  rw [← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right volume hx)

theorem unit_bound {x : ℝ} (h : (m:ℝ) ≤ (↑(a*b:ℕ):ℝ)*x) :
    m ≤ a*b*⌈x⌉₊ := by
  exact_mod_cast h.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil x) (Nat.cast_nonneg _))

theorem clipped (hB : 0 < B) (h : B ≤ count B a * a) :
    B ≤ count B a * min a B := by
  by_cases w : a ≤ B
  · rwa [min_eq_left w]
  rw [min_eq_right (le_of_not_ge w)]
  have pos : 0 < count B a := Nat.pos_of_ne_zero fun z => by rw [z,zero_mul] at h; omega
  exact Nat.le_mul_of_pos_left _ pos

theorem coverage (list : OneGrid.Square G B L η c W) (hB : 0 < B) :
    B^2 ≤ tiles B a b * (min a B * min b B) := by
  rw [sq,tiles,Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul (clipped hB list.left) (clipped hB list.inner)

theorem tile_costs {x y : ℕ} (list : OneGrid.Square G B L η c W) (hB : 0 < B)
    (hL : 0 < L) (hw : 0 < W) (tc : (T:ℝ) ≤ L^c)
    (cover : B^2 ≤ tiles B a b * (x*y)) (tk : (T:ℝ)*L^η ≤ k)
    (arrays : logb 2 L ≤ (u:ℝ)*v) :
    (e+1)*T ≤ 4*(x*y) ∧ G.wires.size ≤ x*y*⌈L^η⌉₊ ∧
    ∃ C : G.Networks u v, C.first.cost ≤ u*v*(x*y)*⌈W⌉₊ ∧
      C.right.cost + C.decode.cost ≤ x*y*⌈L^η⌉₊ := by
  have ex := unit_cost hB cover (show 0 ≤ L^(-c) by positivity)
    ((le_add_of_nonneg_left zero_le_one).trans list.extra)
  obtain ⟨H,first,vector⟩ := list.work (u*v) (by rw [Nat.cast_mul]; exact arrays)
  have area : (↑(a*k:ℕ):ℝ) ≤ (↑(x*y:ℕ):ℝ)*L^η := by
    apply unit_cost hB cover (by positivity)
    rw [Nat.cast_mul]
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
      (Nat.cast_nonneg _)) vector
  have karea : (k:ℝ) ≤ (↑(a*k:ℕ):ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left k list.rows
  have cap : T ≤ x*y := by
    have z := le_of_mul_le_mul_right (tk.trans (karea.trans area)) (by positivity)
    exact_mod_cast z
  have small := small_extras ex hL tc
  refine ⟨by rw [Nat.succ_mul];omega,unit_bound (unit_cost hB cover (by positivity) list.terms),?_⟩
  obtain ⟨C,p,q,r⟩ := reshape H
  refine ⟨C,?_,?_⟩
  · rw [p]
    have bounded : (H.first.cost:ℝ) ≤ (↑(x*y:ℕ):ℝ)*((↑(u*v:ℕ):ℝ)*W) :=
      unit_cost hB cover (by positivity) (first.trans_eq (by ring))
    have upper := bounded.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Nat.le_ceil W) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    rw [← mul_assoc,mul_comm (↑(x*y:ℕ):ℝ)] at upper
    exact_mod_cast upper
  · rw [q,r]
    apply unit_bound
    apply unit_cost hB cover (by positivity)
    rw [Nat.cast_add]
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (Nat.cast_nonneg _)) vector

theorem block_size (ha : 0 < a) (size : (a:ℝ) ≤ L) (hδ : 0 < δ)
    (hN : 1 ≤ (N:ℝ)) (base : L = (N:ℝ)^(1-δ)) (cap : (T:ℝ) ≤ (N:ℝ)^δ) :
    a*T ≤ N ∧ (N:ℝ)^δ ≤ chunks N a := by
  have pos : 0 < (N:ℝ) := by linarith
  have up : (a:ℝ)*(N:ℝ)^δ ≤ N := by
    refine (mul_le_mul_of_nonneg_right size (by positivity)).trans ?_
    rw [base,← Real.rpow_add pos,sub_add_cancel,Real.rpow_one]
  refine ⟨?_,rounded_side ha (Real.one_le_rpow hN hδ.le) up⟩
  exact_mod_cast (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg a)).trans up

end
end ThinMatmul.SectionThree
