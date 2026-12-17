import GuardedTrials

/-! Preserve the three-level witness with the additional guard.
A successful fill already has n q ≤ x at its own level. -/
set_option autoImplicit false
namespace ThinMatmul.Cascade.Compile.Guarded
open Real BudgetTransfer ShortListScale Filter
noncomputable section
variable {A C D ρ δ x y z H S E w : ℝ} {q n u v L m d r t : ℕ}

/-- The order of the levels is independent of the trial parameters. -/
def profile : {d : ℕ} → Book L ρ A d → List ℕ
  | _,.stop => []
  | _,.more n _ tail => n :: profile tail

def Done (book : Book L ρ A d) (x H S E : ℝ) : Prop :=
  ∀ m : ℕ, rows ρ x * cols ρ x ≤ m → ∃ xs ∈ trials (profile book) m,
    ∃ p : Output (rows ρ x) (cols ρ x) d, book.run (rows ρ x) (cols ρ x) xs = some p ∧
      Cost (ρ:=ρ) (x:=x) p.plan.emit.P H S ∧ κ ρ*x - E ≤ logb 2 p.k


theorem stop (a : Level A C ρ x n 0 q y)
    (hd : 0 < δ) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ)
    (enough : 2 ≤ δ*C) (hn : 513 ≤ n) :
    Done (Book.stop (L:=L) (ρ:=ρ) (A:=A)) y (factor 1 (Φ n)) (savingFactor n q) y := by
  obtain ⟨k,_,P,cost,wide⟩ := a.terminal hd lo hi enough hn
  cases P with
  | vector =>
    intro m _
    exact ⟨[],List.mem_cons_self,Output.zero _ _,by rw [Book.run],cost,wide⟩

theorem down {t : Book L ρ A d}
    (a : Level A C ρ x n 0 q y) (b : Level A C ρ y (s n) 0 r z)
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

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 6000 in
theorem carry (get : ∀ q, Φ n ≤ q → Realized n q L ρ A)
    {t : Book L ρ A d} (hn : 513 ≤ n) (ha : 1 ≤ A) (dc : D ≤ C) (hq : Φ n ≤ q) (high : (q:ℝ) ≤ x/n)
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
  refine ⟨_,mem_cross List.cons (fits_entry (by omega : 0 < n) high hm choice) mem,p.append r _ _ _ _ fits,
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

def Pass (g : Reader n L ρ A) (C x y : ℝ) (q : ℕ) :=
  Level A C ρ x n 0 q y ∧
  ∀ {d : ℕ} (tail : Book L ρ A d) (E : ℝ), Done tail y (factor 1 (Φ n)) (savingFactor n q) E →
    Done (.more n g tail) x (wideFactor n q 0 (A+42)) (savingFactor n q) (E+C*q)

theorem three (a : Reader n L ρ A) (b : Reader (s n) L ρ A)
    (c : Reader (s (s n)) L ρ A)
    (p : Pass a C x y q) (u : Pass b C y z r) (v : Pass c C z w t)
    (hd : 0 < δ) (lo : δ ≤ ρ) (hi : ρ ≤ 1-δ)
    (hc : A+42 ≤ C) (cp : 1 ≤ C) (enough : 2 ≤ δ*C) (hn : 513 ≤ s (s n)) :
    Done (layers n (s n) (s (s n)) a b c) x (factor (A+42) (Φ n)) (savingFactor n q)
      ((1+3*C)*q) := by
  have base := stop v.1 hd lo hi enough hn (L:=L)
  have small := down u.1 v.1 hc cp (v.2 _ _ base)
  have mid := down p.1 u.1 hc cp (u.2 _ _ small)
  have hit := p.2 _ _ mid
  rw [wide_zero] at hit
  intro m hm
  obtain ⟨xs,mem,P,eq,cost,wide⟩ := hit m hm
  refine ⟨xs,mem,P,eq,cost,?_⟩
  have rle := (p.1.next u.1).1
  have tle := (u.1.next v.1).1.trans rle
  linarith only [wide,p.1.tail u.1 v.1 cp,mul_le_mul_of_nonneg_left rle (zero_le_one.trans cp),
    mul_le_mul_of_nonneg_left tle (zero_le_one.trans cp)]

def Available (δ A C D : ℝ) (L n : ℕ) : Prop :=
  513 ≤ n ∧ ∀ ρ x : ℝ, δ ≤ ρ → ρ ≤ 1-δ → 3*(n:ℝ)*Φ n ≤ x →
    let q := SharpBoundary.quotient L D n x
    Φ n ≤ q ∧ x/(2*n) ≤ q ∧ (q:ℝ) ≤ x/n ∧
      ∀ a : Reader n L ρ A, ∃ y, Pass a C x y q

theorem levels (hd : 0 < δ) (hl : 184921 ≤ L) (ha : 1 ≤ A) :
    ∃ C D : ℝ, 1 ≤ C ∧ 0 ≤ D ∧ A+42 ≤ C ∧ 2 ≤ δ*C ∧
      ∀ᶠ n : ℕ in atTop, Available δ A C D L n := by
  obtain ⟨B,D,bp,dp,N,fit⟩ := geometry_fixed hd hl ha (panel_positive ha)
  let C := max (A+42) (max B (2/δ))
  have ac : A+42 ≤ C := le_max_left ..
  have bc : B ≤ C := (le_max_left ..).trans (le_max_right ..)
  have cp : 1 ≤ C := bp.trans bc
  have enough : 2 ≤ δ*C := by
    rw [mul_comm,← div_le_iff₀ hd]
    exact (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,D,cp,dp,ac,enough,?_⟩
  filter_upwards [eventually_scale cp,eventually_ge_atTop N,eventually_ge_atTop 513]
    with n sc big hn
  refine ⟨hn,?_⟩
  intro ρ x lo hi large
  obtain ⟨many,low,high,fill⟩ := fit n big ρ x lo hi large
  refine ⟨many,low,high,fun a => ?_⟩
  obtain ⟨y,u,v,z⟩ := fill 0 _ (a _ many).valid
  exact ⟨y,make_level hn ha bc (a _ many).valid z sc many low high,
    fun {_} _ _ h => carry a hn ha bc many high z h⟩


end
end ThinMatmul.Cascade.Compile.Guarded
