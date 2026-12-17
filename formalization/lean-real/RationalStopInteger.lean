import RationalStop

/-! Clear score denominators once on the fixed alphabet. For a variable
word length the running total uses only integer sums and tests against
zero. The scan checks all prefixes for a cyclic start. A final
comparison tests the full word against its required threshold. -/
set_option autoImplicit false
namespace ThinMatmul.RationalStop.Integer
open WindowPower WeightedScan CyclicScans
variable {S : Type}

def common (s : Schedule S) (r : S → ℚ) : ℕ :=
  (s.entries.map (fun i => (r i).den)).prod

theorem positive (s : Schedule S) (r : S → ℚ) : 0 < common s r := by
  unfold common
  induction s.entries with
  | nil => exact Nat.zero_lt_one
  | cons a l ih => exact Nat.mul_pos (r a).den_pos ih

def clear (m : ℕ) (q : ℚ) : ℤ := q.num * ((m/q.den:ℕ):ℤ)

theorem clear_eq (m : ℕ) (q : ℚ) (h : q.den ∣ m) :
    (clear m q:ℚ) = (m:ℚ)*q := by
  have e : ((m/q.den:ℕ):ℚ)*q.den = m := by exact_mod_cast Nat.div_mul_cancel h
  have p : (q.den:ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [clear,Int.cast_mul,Int.cast_natCast,←e,mul_assoc,mul_comm (q.den:ℚ),←
    (div_eq_iff p).mp q.num_div_den,mul_comm]

structure Axis (S : Type) where
  step : S → ℤ
  offset : ℤ

def axis (s : Schedule S) (r : S → ℚ) (γ : ℚ) : Axis S :=
  let m := common s r * γ.den
  ⟨fun i => clear m (r i),clear m γ⟩

theorem axis_exact (s : Schedule S) (r : S → ℚ) (γ : ℚ) :
    let a := axis s r γ
    ∃ m : ℚ, 0 < m ∧ (a.offset:ℚ) = m*γ ∧ ∀ i, (a.step i:ℚ) = m*r i := by
  let m := common s r * γ.den
  have p := Nat.mul_pos (positive s r) γ.den_pos
  refine ⟨m,by exact_mod_cast p,clear_eq _ _ (dvd_mul_left ..),fun i =>
    clear_eq _ _ (dvd_mul_of_dvd_left ?_ _)⟩
  exact List.dvd_prod (List.mem_map.mpr ⟨i,s.covers i,rfl⟩)

structure Scan where
  total : ℤ
  good : Bool
  ops : ℕ
  deriving Repr

/-- Each letter contributes one addition and one nonnegativity check.
All prefixes are visited, including those after an early negative sum. -/
def run (f : ℕ → ℤ) : ℕ → Scan
  | 0 => ⟨0,true,0⟩
  | n+1 =>
    let old := run f n
    let y := old.total + f n
    ⟨y,decide (0 ≤ y) && old.good,old.ops + 2⟩

theorem run_ops (f : ℕ → ℤ) (n : ℕ) : (run f n).ops = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run,ih];omega

theorem run_bound (f : ℕ → ℤ) (n H : ℕ) (cap : ∀ i, (f i).natAbs ≤ H) :
    (run f n).total.natAbs ≤ n*H := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run,Nat.succ_mul]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add ih (cap _))

theorem exact_run (f : ℕ → ℤ) (g : ℕ → ℚ) {m : ℚ} (pos : 0 < m)
    (law : ∀ i, (f i:ℚ) = m*g i) (n : ℕ) :
    ((run f n).total:ℚ) = m*partialSum g n ∧
    ((run f n).good ↔ ∀ j ≤ n, 0 ≤ partialSum g j) := by
  induction n with
  | zero => simp [run,partialSum]
  | succ n ih =>
    have eq : ((run f (n+1)).total:ℚ) = m*partialSum g (n+1) := by
      simp only [run,Int.cast_add,ih.1,law,partialSum,mul_add]
    have cmp : 0 ≤ (run f (n+1)).total ↔ 0 ≤ partialSum g (n+1) := by
      have e (z : ℤ) : (0 ≤ z) ↔ (0:ℚ) ≤ z := by exact_mod_cast Iff.rfl
      rw [e,eq,mul_nonneg_iff_of_pos_left pos]
    refine ⟨eq,?_⟩
    change (decide (0 ≤ (run f (n+1)).total) && (run f n).good) = true ↔ _
    simp only [Bool.and_eq_true,decide_eq_true_eq,cmp,ih.2]
    constructor
    · rintro ⟨last,earlier⟩ j hj
      rcases Nat.eq_or_lt_of_le hj with e|e
      · exact e.symm ▸ last
      exact earlier _ (by omega)
    · intro h; exact ⟨h _ le_rfl,fun j hj => h j (by omega)⟩

structure Answer where
  keep : Bool
  high : Bool
  ops : ℕ
  deriving Repr

/-- The threshold is the same at all cyclic starts of a word.
One multiplication and a final comparison finish the test. -/
def probe (a : Axis S) (x : List S) (i : ℕ) : Answer :=
  let z := run (fun j => stream a.step x (i+j)) x.length
  ⟨z.good,decide ((x.length:ℤ)*a.offset ≤ z.total),z.ops + 2⟩

theorem probes (a : Axis S) (x : List S) (i : ℕ) :
    (probe a x i).ops = 2*(x.length+1) := by simp only [probe,run_ops];omega

theorem at_word (s : Schedule S) (r : S → ℚ) (γ : ℚ) (x : List S) (i : ℕ) :
    (probe (axis s r γ) x i).keep = mask r x i ∧
      (i = 0 → (probe (axis s r γ) x i).high = decide ((x.length:ℚ)*γ ≤ value r x)) := by
  obtain ⟨m,p,offset,step⟩ := axis_exact s r γ
  have clear (j : ℕ) : ((stream (axis s r γ).step x j:ℤ):ℚ) = m*stream r x j := by
    simp only [stream]
    split <;> simp [step]
  have res := exact_run (fun j => stream (axis s r γ).step x (i+j))
    (fun j => stream r x (i+j)) p (fun j => clear _) x.length
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [mask,succeeds_iff]
    exact res.2
  · intro e
    subst i
    simp only [Nat.zero_add,WeightedScan.total] at res
    simp only [probe,Nat.zero_add,decide_eq_decide]
    rw [← Int.cast_le (R:=ℚ),Int.cast_mul,Int.cast_natCast,offset,res.1,
      mul_left_comm,mul_le_mul_iff_right₀ p]

end ThinMatmul.RationalStop.Integer
