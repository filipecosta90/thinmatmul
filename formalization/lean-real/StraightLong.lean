import StraightRates

namespace ThinMatmul.Aspect
open Real (logb)
open Filter Topology
open Straight (MM)
noncomputable section
variable {D : ℝ}

theorem AnyShape.long (T : AnyShape D) {k : ℕ → ℝ} {m : ℕ → ℕ}
    (large : Tendsto (fun i => logb 2 (m i)) atTop atTop)
    (positive : ∀ᶠ i in atTop, 1 ≤ k i)
    (small : Tendsto (fun i => k i/(logb 2 (m i)/logb 2 (logb 2 (m i)))^(1/4:ℝ)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∃ P : MM (m i) ⌈(m i:ℝ)^k i⌉₊ (m i), P.Correct ∧
        (P.work:ℝ) ≤ (m i:ℝ)^(1+k i+(1+ε i)/(4*k i)) := by
  let l := fun i => logb 2 (m i)
  let ε := fun i => 4*D*((1+min (psi ((k i+1)*l i)) (chi (l i)))*k i/l i)
  have lim := (long_error large positive small).const_mul (4*D)
  rw [mul_zero] at lim
  refine ⟨ε,lim,?_⟩
  filter_upwards [positive,large.eventually (eventually_ge_atTop 2)] with i hk hl
  have mh : 1 < (m i:ℝ) := by
    by_contra! h
    have lo : (0:ℝ) ≤ m i := by positivity
    have := Real.logb_nonpos_iff (by norm_num : (1:ℝ)<2) (show 0 < (m i:ℝ) from lo.lt_of_ne (by rintro h; rw [← h] at hl; norm_num at hl))
    linarith [this.mpr h]
  have kh : 0 < k i := by linarith
  let s : Size := ⟨k i,1,1,zero_le_one,le_rfl,hk⟩
  have t := T.scaled (a:=1) (b:=k i) (c:=1) s mh (List.Perm.swap _ _ _)
  rw [Real.rpow_one,Nat.ceil_natCast] at t
  obtain ⟨P,ok,w⟩ := t
  refine ⟨P,ok,w.trans_eq ?_⟩
  have lh : 0 < l i := by unfold l; linarith
  change (m i:ℝ)^(exponent (k i) 1 1+D*(1+min
    (psi (k i*l i + 1*l i)) (chi (1*l i)))/l i) = _
  rw [← add_mul,one_mul,square_example hk]
  congr 1
  unfold ε
  field_simp
  ring

end
end ThinMatmul.Aspect
