import MeshGrowth
/-! Costed assembly for every orientation. The complete trial charge
includes the geometric candidate factor at every batch in the recipe. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ThinMatmul.Aspect.Mesh
open Scale Straight WordRAM ShortListScale
variable {n j C N : ℕ} {s : Size} {ad : Filtered C}
  {M : Meter C ad} {A B D a b c x : ℝ}

theorem invoice (M : Meter C ad) (hp : 0 < C) (ha : 3*(C:ℝ)+100000 ≤ A)
    (copies : Supply C A N ad) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (s : Size) (a b c : ℝ), [a,b,c].Perm [s.a,s.b,s.c] →
      ∃ p : Script C ad (side a) (side b) (side c),
        Bound M p (s.x+D*(1+s.err)) ∧ Under (s.x+D*(1+s.err)) p.args ∧ p.length ≤ 11 := by
  obtain ⟨B,R⟩ := rules M hp ha copies
  let K := 40*(A+4)+10
  have h : 0 ≤ K+1 := by unfold K;linarith [R.cost]
  have z : 0 ≤ B+4 := by linarith [R.cutoff]
  refine ⟨3*(K+1)*(B+4)+4,by linarith [mul_nonneg h z],?_⟩
  intro s a b c order
  obtain ⟨p,v,r,l⟩ := (R.growing s).reorder order
  have e : s.x+3*(K+1)*(B+4)*(1+s.err)+4 ≤
      s.x+(3*(K+1)*(B+4)+4)*(1+s.err) := by linarith [s.err_nonneg]
  exact ⟨p,v.mono e,r.mono e,l⟩

theorem Bound.fee {a b c : ℕ} {p : Script C ad a b c} (g : Bound M p x) :
    (p.fee M:ℝ) ≤ 2^((x+2)*(M.degree+21:ℝ)) := by
  rw [Script.fee,Nat.cast_mul]
  exact (exp_mul (by positivity) g.count g.bill).trans (exp_mono (by linarith))

namespace Invoice

theorem axis (o : [a,b,c].Perm [s.a,s.b,s.c])
    (p : Script C ad (side a) (side b) (side c)) :
    (2:ℝ)^s.a ≤ p.run.P.work := by
  apply (low_side _).trans
  apply Nat.cast_le.mpr
  have v := all_areas p.run.valid (side_pos _) (side_pos _) (side_pos _)
  simp only [WordRAM.area,max_le_iff] at v
  refine le_trans ?_ (show p.run.P.products ≤ p.run.P.work by unfold Bilinear.work;omega)
  have h := o.mem_iff.mpr (show s.a ∈ [s.a,s.b,s.c] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact (Nat.le_mul_of_pos_right _ (side_pos _)).trans v.1.1
  · exact (Nat.le_mul_of_pos_left _ (side_pos _)).trans v.1.1
  · exact (Nat.le_mul_of_pos_left _ (side_pos _)).trans v.1.2

theorem exponent (s : Size) : s.x ≤ 3*s.a := by
  rcases s.hb.eq_or_lt with h|h
  · have e := s.hc.antisymm' (s.cb.trans_eq h.symm)
    rw [Size.x,e,Aspect.zero]
    linarith [s.ba]
  exact (limits h s.ba s.hc s.cb).2.2

theorem error (s : Size) : s.err ≤ s.a+2 := by
  refine le_trans (min_le_right _ _) ?_
  rcases le_total s.b 2 with h|h
  · exact (chi_small s.hb h).trans (by linarith [s.ba,s.hb])
  have positive : 0 < s.b := by linarith
  rw [chi]
  apply (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (log_pos s.hb).le (log_le h) (by norm_num : (0:ℝ) ≤ 1/4))
    (by positivity : 0 ≤ s.b^(3/4:ℝ))).trans
  rw [←Real.rpow_add positive]
  norm_num
  linarith [s.ba]

noncomputable def power (D : ℝ) (k : ℕ) := ⌈D+3⌉₊ * (k+21)

theorem size (hd : 1 ≤ D) (p : Script C ad (side a) (side b) (side c))
    (o : [a,b,c].Perm [s.a,s.b,s.c]) (k : ℕ) :
    (2:ℝ)^((s.x+D*(1+s.err)+2)*(k+21:ℝ)) ≤ ((8:ℝ)*p.run.P.work)^(power D k) := by
  have p₀ := axis o p
  have raised : (2:ℝ)^(3+s.a) ≤ 8*p.run.P.work := by
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    norm_num
    gcongr
  apply le_trans _ (pow_le_pow_left₀ (by positivity) raised _)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),power,Nat.cast_mul,Nat.cast_add,
    Nat.cast_ofNat,←mul_assoc]
  refine exp_mono (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hb : 0 ≤ 3 + s.a := by linarith [s.hb,s.ba]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hb)
  linarith only [exponent s,mul_le_mul_of_nonneg_left (error s) (by linarith : 0 ≤ D)]

theorem small (hd : 1 ≤ D) (o : [a,b,c].Perm [s.a,s.b,s.c])
    {p : Script C ad (side a) (side b) (side c)}
    (g : Bound M p (s.x+D*(1+s.err))) (args : Under (s.x+D*(1+s.err)) p.args) :
    p.fee M ≤ (8*p.run.P.work)^power D M.degree ∧
    ∀ v ∈ p.args, v ≤ (8*p.run.P.work)^power D M.degree := by
  have e := size hd p o M.degree
  refine ⟨by exact_mod_cast g.fee.trans e,?_⟩
  intro v hv
  have high : (2:ℝ)^(s.x+D*(1+s.err)) ≤ (2:ℝ)^((s.x+D*(1+s.err)+2)*(M.degree+21:ℝ)) := by
    refine exp_mono (le_trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) ?_)
    exact le_mul_of_one_le_right (by linarith [g.nonneg])
      (by linarith [Nat.cast_nonneg (α:=ℝ) M.degree])
  exact_mod_cast (args _ hv).trans (high.trans e)

end Invoice
end ThinMatmul.Aspect.Mesh
