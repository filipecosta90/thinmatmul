import CascadeBudget
import StraightScript

/-! A single call to the grouped construction pays for both the number
of product gates and the work of the very same integer program. -/
namespace ThinMatmul.Cascade
open Real BudgetTransfer ShortListScale
open ScanCost (cutoff)
noncomputable section
variable {n q M L u v c : ℕ} {A ρ x y D : ℝ} {F : Formula}

theorem room_for_arrays (ha : 1 ≤ A) (large : 2^(panelExponent A*q) ≤ min u v) :
    q ≤ u*v ∧ 0 < u ∧ 0 < v := by
  obtain ⟨p,r⟩ := lt_min_iff.mp ((Nat.two_pow_pos _).trans_le large)
  have enough := Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left q (panel_positive ha))).trans
      (le_min_iff.mp large).1)
  exact ⟨enough.trans (Nat.le_mul_of_pos_right _ r),p,r⟩

theorem Fill.padded (z : Fill F n q M (panelExponent A) D ρ x y u v)
    (hn : 0 < n) :
    area F.I F.x F.y*((u:ℝ)*v) ≤ vol x*(1+discount n q M) := by
  have b := vol_le ρ y
  rw [z.size] at b
  have p : 0 ≤ vol x := by unfold vol; positivity
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b
    (show 0 ≤ (F.x:ℝ)*F.y by positivity)) (show 0 ≤ (u:ℝ)*v by positivity)).trans
      (z.pad.trans (mul_le_mul_of_nonneg_left (add_le_add_right (discount_bound hn).1 _) p))

abbrev Instructions (ρ x : ℝ) (k d : ℕ) :=
  Straight.Script (side (2*(1-ρ)) x) (side (2*ρ) x) k d

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem step_with {d : ℕ} (hn : 513 ≤ n) (ha : 1 ≤ A) (h : IntegralFamily n q M L ρ A F)
    (z : Fill F n q M (panelExponent A) D ρ x y u v)
    (rec₀ : Instructions ρ y c d) (hc : 0 < c)
    (child : Cost rec₀.emit.P (factor 1 (Φ n)) (savingFactor n q))
    (B : GroupedRect.Combine.Batch F.list u v)
    (b₁ : IntegerGates.Plain B.first.gates) (b₂ : IntegerGates.Plain B.right.gates)
    (b₃ : IntegerGates.Plain B.decode.gates)
    (f : (B.first.cost:ℝ) ≤ (u:ℝ)*v*area F.I F.x F.y*wideFactor n q M A)
    (vec : (B.right.cost:ℝ)+B.decode.cost ≤ area F.I F.x F.y*factor A q) :
    let plan := Straight.Script.stage rec₀ F.list B h.valid b₁ b₂ b₃ h.fits.copies
      (h.fits.nonempty.trans_le (le_min_iff.mp h.fits.fits).1) h.fits.nonempty
      (room_for_arrays ha z.arrays).2.1 (room_for_arrays ha z.arrays).2.2
      z.rows z.cols (side_pos _ _) (side_pos _ _) hc
    Cost plan.emit.P (wideFactor n q M (A+42)) (discount n q M) := by
  let P := rec₀.emit.P
  let _ : DecidableEq P.W := rec₀.emit.eq
  have ok : P.Correct := rec₀.emit.ok
  let H := factor 1 (Φ n)
  let W := wideFactor n q M A
  let S := discount n q M
  have nn : 0 < n := by omega
  have xk := (le_min_iff.mp h.fits.fits).1
  have yk := (le_min_iff.mp h.fits.fits).2
  have kp := h.fits.nonempty
  have hp := Straight.positive P ok (side_pos _ _) (side_pos _ _) hc
  obtain ⟨_,pu,pv⟩ := room_for_arrays ha z.arrays
  intro plan
  let t := Straight.span u v
  obtain ⟨pt,_,_,cap⟩ := Straight.span_spec pu pv
  obtain ⟨_,g,gr,pr,wr⟩ :=
    Straight.plug_spec P ok hp F.list h.valid B b₁ b₂ b₃ h.fits.copies
      (kp.trans_le xk) kp pu pv z.rows z.cols (le_refl (c*F.k))
  have arr := z.arrays
  unfold panelExponent at arr
  have jpos : 0 < 262144 := by decide
  generalize 262144 = j at cap arr jpos
  obtain ⟨_,_,_,tu,tv,ts⟩ := panel_floor (M:=M) (q:=q) (u:=u) (v:=v) (t:=t) jpos ha nn arr cap
  clear cap arr
  have high : 1 ≤ H := one (by norm_num) _
  have high' : 1 ≤ W := width_one (by linarith)
  have wh := one_le_mul_of_one_le_of_one_le high high'
  have ss : savingFactor n q ≤ S := by
    unfold S discount
    split
    · exact le_rfl
    · simpa [discount] using (discount_bound (q:=q) (M:=0) nn).2
  have sm : S ≤ 1 := (discount_bound nn).2
  have pw := enlarge child (zero_le_one.trans high) saving_pos le_rfl ss
  have outer := pw.work
  have prod := pw.products
  rw [z.size] at outer prod
  have batches := batch_bound h.fits.copies high sm prod
  have eq : (g:ℝ)*t ≤ (P.products*((F.x:ℝ)*F.y) + cutoff P.products F.I * (F.e:ℝ))*t +
      cutoff P.products F.I*(F.t:ℝ) := by exact_mod_cast gr
  have xx : 0 ≤ (F.x:ℝ)*F.y := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have gp : (g:ℝ) ≤ area F.I F.x F.y * (1+7*(H*W)*S) :=
    group_count (Nat.cast_nonneg _) xx (Nat.cast_pos.mpr pt)
      (Nat.cast_nonneg _) high high' discount_pos ts nonneg
      batches prod h.costs.extra h.costs.terms eq
  have base := z.padded nn
  have pos : 0 ≤ vol x := by unfold vol; positivity
  have raise : 2199023255552 * (H * W) ≤ wideFactor n q M (A+42) :=
    absorb (phi_bounds hn).1
  refine ⟨?_,?_⟩
  · have gw : (g:ℝ) ≤ area F.I F.x F.y * (1+7*(H*W)) :=
      gp.trans (mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_of_le_one_right (mul_nonneg (by norm_num) (zero_le_one.trans wh)) sm) _) area_pos)
    have pad := base.trans (mul_le_mul_of_nonneg_left (by linarith only [sm] : 1+discount n q M ≤ 2) pos)
    have w := (Nat.cast_le (α:=ℝ)).mpr wr
    push_cast at w
    apply w.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left raise pos)
    have uy : (F.y:ℝ)*F.k ≤ (F.x:ℝ)*F.y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr xk) (Nat.cast_nonneg _)
    have vz : (F.x:ℝ)*F.k ≤ (F.x:ℝ)*F.y := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr yk) (Nat.cast_nonneg _)
    exact group_work (Nat.cast_nonneg _) xx
      (by exact_mod_cast (show 1 ≤ u from pu)) (by exact_mod_cast (show 1 ≤ v from pv)) pos high high'
      tu tv (Nat.cast_nonneg _) batches (Nat.cast_nonneg _) outer uy vz f
      ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans vec)
      ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans vec) pad gw
  · have one_t := (one (by linarith : 0 ≤ A) q).trans ts
    have p := (Nat.cast_le (α:=ℝ)).mpr pr
    push_cast at p
    have cost := group_products pos (by positivity) (by positivity) wh discount_pos sm one_t base gp p
    have small : 255 * (H*W) ≤ wideFactor n q M (A+42) :=
      (mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans wh)).trans raise
    exact cost.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_right small discount_pos) _) pos)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
theorem step {d : ℕ} (hn : 513 ≤ n) (ha : 1 ≤ A) (h : IntegralFamily n q M L ρ A F)
    (z : Fill F n q M (panelExponent A) D ρ x y u v)
    (rec₀ : Instructions ρ y c d) (hc : 0 < c)
    (child : Cost rec₀.emit.P (factor 1 (Φ n)) (savingFactor n q)) :
    ∃ plan : Instructions ρ x (c*F.k) (d+1),
      Cost plan.emit.P (wideFactor n q M (A+42)) (discount n q M) := by
  obtain ⟨room,_,_⟩ := room_for_arrays ha z.arrays
  obtain ⟨B,b₁,b₂,b₃,f,vec⟩ := h.costs.networks u v room
  exact ⟨_,step_with hn ha h z rec₀ hc child B b₁ b₂ b₃ f vec⟩

end
end ThinMatmul.Cascade
