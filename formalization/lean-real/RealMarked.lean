import Panel

/-!
# Shared marked rows at an arbitrary real threshold

For depth d choose a = ⌈ηd⌉ and b = d. Rounding up leaves the
requested rows unchanged and only increases the guaranteed fraction
of successful starts. One packet code works for every batch size.
-/

namespace ThinMatmul.MarkedRows
open ThinMatmul.Transpose ThinMatmul.ScanCircuit ThinMatmul.ScanCost
open ThinMatmul.WeightedRows ThinMatmul.PacketRecovery

theorem cutoff_real {d k : ℕ} (hd : 0 < d) (η : ℝ) :
    cutoff (⌈η*d⌉₊*d) d ≤ k ↔ η*d ≤ (k:ℝ) := by
  rw [cutoff_le_iff hd, mul_le_mul_iff_left₀ hd,Nat.ceil_le]

theorem parameters {d m r : ℕ} {η : ℝ} (hd : 0 < d)
    (hη : 0 < η) (one : η ≤ 1) (small : (r:ℝ) ≤ (4:ℝ)^(-2/η) * m) :
    0 < ⌈η*d⌉₊ ∧ ⌈η*d⌉₊ ≤ d ∧ 16^d*r^⌈η*d⌉₊ ≤ m^⌈η*d⌉₊ := by
  obtain ⟨_,gap⟩ := marked_gap hη small (k := 2*d) (t := ⌈η*d⌉₊)
    (by push_cast; nlinarith [Nat.le_ceil (η*d)])
  rw [pow_mul,show 4^2 = (16:ℕ) by decide] at gap
  exact ⟨Nat.ceil_pos.mpr (by positivity),
    Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) one),gap⟩

theorem requested_real {I : Type} (rows : List I) (mark : I → Bool) {d : ℕ}
    (hd : 0 < d) (η : ℝ) :
    requested rows mark ⌈η*d⌉₊ d d =
      (words rows d).filter fun row => decide (η*d ≤ (row.countP mark:ℝ)) := by
  simp only [requested,cutoff_real hd]

private theorem cost_real {d c B m L W : ℕ} {η : ℝ} (hd : 0 < d)
    (cost : W*⌈η*d⌉₊ ≤ c*d*B*m^d*L) :
    (W:ℝ)*η ≤ (c:ℝ)*B*(m:ℝ)^d*L := by
  have p : (0:ℝ) < d := by exact_mod_cast hd
  apply le_of_mul_le_mul_right _ p
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)).trans ?_
  rw [show (c:ℝ)*B*(m:ℝ)^d*L*d = (c:ℝ)*d*B*(m:ℝ)^d*L by ring]
  exact_mod_cast cost

universe u
variable {I J : Type} {K : Type u} [CommRing K] [DecidableEq I] [DecidableEq J]
    (N : Network K J I) (mark : I → Bool) {d : ℕ} {η : ℝ}

/-- The actual two schedules with the same real cutoff used for
the row count, forward outputs and transpose inputs. -/
def RealShared (C : Code K ⌈η*d⌉₊ d d) (B : ℕ) (L : ℝ) : Prop :=
  let a := ⌈η*d⌉₊
  let rows := (words N.outputs.entries d).filter
    (fun row => decide (η*d ≤ (row.countP mark:ℝ)))
  (rows.length:ℝ) ≤ ((N.inputs.size:ℝ)/8)^d ∧
  (allCost N mark a d C.E B:ℝ)*η ≤ (100*16*4609)*B*(N.inputs.size:ℝ)^d*L ∧
  (reverseAllCost N mark a d C.E B:ℝ)*η ≤ (401*16*4609)*B*(N.inputs.size:ℝ)^d*L ∧
  (∀ (X : Fin B → List J → K) (i : Fin B) (row : List I), row.length = d →
    η*d ≤ (row.countP mark:ℝ) →
    allBatches N mark a d C.E C.C C.pos X i row =
      sumOn (words N.inputs.entries d) (fun t => coeff (matrix N) row t * X i t)) ∧
  (∀ (Y : Fin B → List I → K) (i : Fin B) (t : List J), t ∈ words N.inputs.entries d →
    reverseAll N mark a d C.E C.C C.pos Y i t =
      sumOn rows (fun row => coeff (matrix N) row t * Y i row))

/-- The earlier marked-row lemma for B ≥ d with an integer cost allowance L. -/
theorem marked_rows_real {L : ℕ} (hd : 0 < d) (hη : 0 < η) (one : η ≤ 1)
    (hm : N.outputs.entries.countP (fun i => !mark i) = N.inputs.size)
    (small : (N.outputs.entries.countP mark:ℝ) ≤ (4:ℝ)^(-2/η) * N.inputs.size)
    (hL : 0 < L) (base : N.cost ≤ N.inputs.size*L) :
    ∃ C : Code K ⌈η*d⌉₊ d d, ∀ B ≥ d, RealShared N mark (η := η) C B L := by
  obtain ⟨ha,hab,gap⟩ := parameters hd hη one small
  obtain ⟨C,ok⟩ := marked_rows N mark ha hab hd hm gap hL base
  refine ⟨C,?_⟩
  intro B many
  obtain ⟨count,work,back,run,rev⟩ := ok B many
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [← requested_real _ _ hd,requested_size,div_pow]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast count
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using cost_real hd work
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using cost_real hd back
  · exact fun X i row len keep => run X i row len ((cutoff_real hd η).mpr keep)
  · rw [← requested_real _ _ hd]
    exact rev

/-- A real operation allowance can be rounded up at cost at most
a factor two. -/
theorem allowance {W m : ℕ} {L : ℝ} (hL : 1 ≤ L) (base : (W:ℝ) ≤ m*L) :
    0 < ⌈L⌉₊ ∧ W ≤ m*⌈L⌉₊ ∧ (⌈L⌉₊:ℝ) ≤ 2*L := by
  have pos : 0 < L := zero_lt_one.trans_le hL
  refine ⟨Nat.ceil_pos.mpr pos,?_,?_⟩
  · have := base.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil L) (Nat.cast_nonneg _))
    exact_mod_cast this
  · linarith [Nat.ceil_lt_add_one pos.le]

/-- Shared scans and their transpose for arbitrary real η and L. -/
theorem shared_real {L : ℝ} (hd : 0 < d) (hη : 0 < η) (one : η ≤ 1)
    (hm : N.outputs.entries.countP (fun i => !mark i) = N.inputs.size)
    (small : (N.outputs.entries.countP mark:ℝ) ≤ (4:ℝ)^(-2/η) * N.inputs.size)
    (hL : 1 ≤ L) (base : (N.cost:ℝ) ≤ N.inputs.size*L) :
    ∃ C : Code K ⌈η*d⌉₊ d d, ∀ B ≥ d, RealShared N mark (η := η) C B (2*L) := by
  obtain ⟨pos,budget,bound⟩ := allowance hL base
  obtain ⟨C,ok⟩ := marked_rows_real N mark hd hη one hm small pos budget
  refine ⟨C,?_⟩
  intro B many
  obtain ⟨count,work,back,run,rev⟩ := ok B many
  exact ⟨count,work.trans (mul_le_mul_of_nonneg_left bound (by positivity)),
    back.trans (mul_le_mul_of_nonneg_left bound (by positivity)),run,rev⟩

end ThinMatmul.MarkedRows
