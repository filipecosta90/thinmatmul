import OneGridWitness

/-! Each tile uses the certified list networks, including one
joint pass for every requested number of arrays. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5500
namespace ThinMatmul.OneGrid
open ScanCircuit MultiTensor GroupedRect FiniteFormula
open Copies (combine major minor join_split sum_blocks)
open Real Filter ShortListScale
noncomputable section
universe w
variable {K : Type w} [Field K] {N a b k u v e : ℕ} {Q : Type}

variable {η c W L : ℝ} {F : Formula}

theorem area (h : Short.{w} (η/2) L c W F) :
    F.x * F.y * (height F*height F) ≤ F.m ∧
    F.y*F.k*height F ≤ F.m ∧ F.x*F.k*F.I ≤ F.m ∧
    height F*F.x*(1*F.k) ≤ F.m := by
  have hh : height F*height F ≤ F.I := Nat.sqrt_le _
  have hi : height F ≤ F.I := (Nat.le_mul_of_pos_right _ (Nat.sqrt_pos.mpr h.copies)).trans hh
  have x := (le_min_iff.mp h.fits).1
  have y := (le_min_iff.mp h.fits).2
  unfold Formula.m
  refine ⟨(Nat.mul_le_mul_left _ hh).trans (by apply le_of_eq;ring),?_,?_,?_⟩
  · exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ x) hi).trans (by apply le_of_eq;ring)
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ y)).trans (by apply le_of_eq;ring)
  · rw [one_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hi) y

theorem costs (K : Type w) [Field K] (h : Short.{w} (η/2) L c W F)
    (hw : 0 < W) (fit : Allow L η c (side F)) (t : ℕ) (ht : logb 2 L ≤ t) :
    ∃ C : (ShortGrid.trim (F.reduce K) (Nat.sqrt_le F.I)).Networks t 1,
      (mult F:ℝ)*C.first.cost ≤ (t:ℝ)*(side F:ℝ)^2*(16*(1+W)) ∧
      (mult F:ℝ)*((C.right.cost:ℝ)+C.decode.cost+(height F*F.x:ℕ)*(↑(1*F.k:ℕ):ℝ)) ≤
        (side F:ℝ)^2*L^η := by
  obtain ⟨_,_,_,_,bound⟩ := spans h
  obtain ⟨B,p,q⟩ := h.maps K t 1 (by simpa using ht)
  obtain ⟨C,x,y,z⟩ := ShortGrid.maps (F.reduce K) (Nat.sqrt_le F.I) B
  obtain ⟨a,b,d,e⟩ := area h
  refine ⟨C,?_,?_⟩
  · have w : (C.first.cost:ℝ) ≤ (t:ℝ)*F.m*(1+W) := by
      rw [x]
      have u : ((F.x*F.y*(height F*height F):ℕ):ℝ) ≤ F.m := by exact_mod_cast a
      change (((t*1*(F.x*F.y*(height F*height F)) + B.first.cost):ℕ):ℝ) ≤ _
      rw [Nat.cast_add,Nat.mul_one,Nat.cast_mul]
      push_cast at p
      linarith only [p,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) t)]
    apply (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _)).trans
    linarith only [mul_le_mul_of_nonneg_right bound (show 0 ≤ (t:ℝ)*(1+W) by positivity)]
  · have w : (C.right.cost:ℝ)+C.decode.cost+(height F*F.x:ℕ)*(↑(1*F.k:ℕ):ℝ) ≤
        F.m*(L^(η/2)+3) := by
      have r : C.right.cost ≤ F.m + B.right.cost := y.le.trans (Nat.add_le_add_right b _)
      have s := z.trans (Nat.add_le_add_left d _)
      have l : (C.right.cost:ℝ) ≤ F.m+(B.right.cost:ℝ) := by exact_mod_cast r
      have u : (C.decode.cost:ℝ) ≤ (B.decode.cost:ℝ)+F.m := by exact_mod_cast s
      have v : ((height F*F.x:ℕ):ℝ)*(↑(1*F.k:ℕ):ℝ) ≤ F.m := by exact_mod_cast e
      linarith only [q,l,u,v]
    refine (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right bound (by have := fit.lo;positivity)).trans fit.terms
end
end ThinMatmul.OneGrid
