import CatalogResult

/-! A successful trial at the smaller rectangle extends by the five
integer parameters of a fill. The chosen batch is computed from the
catalogue, so its three networks are fixed before the cost proof. -/
namespace ThinMatmul.Cascade.Compile
open Real BudgetTransfer ShortListScale
noncomputable section
variable {A C D ρ δ x y z H S E : ℝ} {q n u v L m d r : ℕ}

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 6000 in
theorem carry (get : ∀ q, Φ n ≤ q → Realized n q L ρ A)
    {t : Book L ρ A d} (hn : 513 ≤ n) (ha : 1 ≤ A) (dc : D ≤ C) (hq : Φ n ≤ q)
    (z : Fill (get q hq).F n q 0 (panelExponent A) D ρ x y u v)
    (h : Done t y (factor 1 (Φ n)) (savingFactor n q) E) :
    Done (.more n get t) x (wideFactor n q 0 (A+42)) (savingFactor n q) (E+C*q) := by
  let r := get q hq
  intro m hm
  obtain ⟨choice,sides⟩ := bounds ha r.valid z hm
  obtain ⟨rest,mem,p,eq,cost,wide⟩ := h (2*m) sides
  obtain ⟨room,pu,pv⟩ := room_for_arrays ha z.arrays
  let B := r.batch u v room
  have fits : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<rows ρ y ∧ 0<cols ρ y ∧
      rows ρ x ≤ rows ρ y*r.F.x*u ∧ cols ρ x ≤ cols ρ y*r.F.y*v :=
    ⟨room,pu,pv,side_pos _ _,side_pos _ _,z.rows,z.cols⟩
  refine ⟨_,mem_cross List.cons choice mem,p.append r _ _ _ _ fits,
    Book.run_more get t hq p rest eq fits,?_,?_⟩
  · have hit := step_with hn ha r.valid z p.plan p.pos cost B.val B.property.1
      B.property.2.1 B.property.2.2.1 B.property.2.2.2.1 B.property.2.2.2.2
    exact hit
  · change _ ≤ logb 2 ((p.k*r.F.k:ℕ):ℝ)
    have kp := p.pos
    have hp := r.valid.fits.nonempty
    rw [Nat.cast_mul,Real.logb_mul (by positivity) (by positivity)]
    have w := z.width
    change κ ρ*x - κ ρ*y + 2*κ ρ*(0:ℕ)*q - D*q ≤ Real.logb 2 r.F.k at w
    push_cast at w
    linarith only [wide,w,mul_le_mul_of_nonneg_right dc (Nat.cast_nonneg (α:=ℝ) q)]

end
end ThinMatmul.Cascade.Compile
