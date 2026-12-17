import TiltFirst

/-! A guarded trial that permits a different row multiplier at the root. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real Filter
variable {A C D ρ δ x y z H S E w : ℝ} {M q n u v L m d r t : ℕ}

def Witness (get : Runtime d) (levels : List ℕ) (ρ x H S E : ℝ) : Prop :=
  ∀ m : ℕ, rows ρ x * cols ρ x ≤ m → ∃ xs ∈ trials levels m,
    ∃ p : Output (rows ρ x) (cols ρ x) d, get (rows ρ x) (cols ρ x) xs = some p ∧
      Cost (ρ:=ρ) (x:=x) p.plan.emit.P H S ∧ κ ρ*x - E ≤ logb 2 p.k

theorem descend {t : Book L ρ A d}
    (a : Level A C ρ x n M q y) (b : Level A C ρ y (s n) 0 r z)
    (hc : A+42 ≤ C) (one : 1 ≤ C)
    (h : Done t y (wideFactor (s n) r 0 (A+42)) (savingFactor (s n) r) E) :
    Done t y (factor 1 (Φ n)) (savingFactor n q) E := by
  intro m hm
  obtain ⟨xs,mem,p,eq,cost,wide⟩ := h m hm
  rw [wide_zero] at cost
  refine ⟨xs,mem,p,eq,enlarge cost nonneg saving_pos ?_ ?_,wide⟩
  · unfold factor
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans a.scale.shrink
  · unfold savingFactor
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) q) one)
      (sq_nonneg (n:ℝ))).trans (a.next b).2


theorem carry (get : Lookup n M L ρ A)
    {t : Book L ρ A d} (hn : 513 ≤ n) (ha : 1 ≤ A) (dc : D ≤ C) (hq : Φ n ≤ q) (high : (q:ℝ) ≤ x/n)
    (z : Fill (get q hq).F n q M (panelExponent A) D ρ x y u v)
    (h : Done t y (factor 1 (Φ n)) (savingFactor n q) E) :
    Witness (run get t.run) (n :: profile t) ρ x (wideFactor n q M (A+42))
      (discount n q M) (E+C*q-2*κ ρ*M*q) := by
  let r := get q hq
  intro m hm
  obtain ⟨choice,sides⟩ := bounds ha r.valid z hm
  obtain ⟨rest,mem,p,eq,cost,wide⟩ := h (2*m) sides
  obtain ⟨room,pu,pv⟩ := room_for_arrays ha z.arrays
  let B := r.batch u v room
  have fits : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<rows ρ y ∧ 0<cols ρ y ∧
      rows ρ x ≤ rows ρ y*r.F.x*u ∧ cols ρ x ≤ cols ρ y*r.F.y*v :=
    ⟨room,pu,pv,side_pos _ _,side_pos _ _,z.rows,z.cols⟩
  refine ⟨_,mem_cross List.cons (fits_entry (by omega : 0 < n) high hm choice) mem,attach p r _ _ _ _ fits,
    hit get t.run hq p rest eq fits,?_,?_⟩
  · have step := step_with hn ha r.valid z p.plan p.pos cost B.val B.property.1
      B.property.2.1 B.property.2.2.1 B.property.2.2.2.1 B.property.2.2.2.2
    exact step
  · change _ ≤ logb 2 ((p.k*r.F.k:ℕ):ℝ)
    have kp := p.pos
    have hp := r.valid.fits.nonempty
    rw [Nat.cast_mul,Real.logb_mul (by positivity) (by positivity)]
    have w := z.width
    change κ ρ*x - κ ρ*y + 2*κ ρ*M*q - D*q ≤ Real.logb 2 r.F.k at w
    linarith only [wide,w,mul_le_mul_of_nonneg_right dc (Nat.cast_nonneg (α:=ℝ) q)]


end ThinMatmul.Cascade.Compile.Guarded.First
