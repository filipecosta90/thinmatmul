import GuardedGrade
import StraightStopped

/-! Bound the magnitudes *before* clearing the denominators of an
entire alphabet. The cost of a single score depends on the size of
its own row table, not on a common period of all centered grades. -/
namespace ThinMatmul.BudgetTransfer.RamScore
open WindowPower WeightedScan
variable {S : Type} {b : Band S ℚ} {n d C : ℕ} {rows : List S}

def cap (n d C L : ℕ) := (n^C+2*d+1)*((L+1)*n*(C*n+1)*n^2)

theorem fraction {x : ℚ} {a : ℤ} {k : ℕ} (hk : 0<k)
    (eq : x = (a:ℚ)/(k:ℚ)) : x.num.natAbs ≤ a.natAbs ∧ x.den ≤ k := by
  have h : x = Rat.divInt a k := by rw [Rat.divInt_eq_div, Int.cast_natCast,eq]
  obtain ⟨m,ha,hd⟩ := Rat.num_den_mk (by positivity) h
  have hm : m ≠ 0 := by
    intro z
    rw [z,zero_mul] at hd
    exact (by positivity : (k:ℤ) ≠ 0) hd
  constructor
  · rw [ha,Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hm)
  have a := congrArg Int.natAbs hd
  rw [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast] at a
  rw [a]
  exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hm)

theorem ratio_bounds (n d : ℕ) (hn : 0<n) :
    (ratio n d).num.natAbs ≤ d ∧ (ratio n d).den ≤ n^2 := by
  have q : ratio n d = ((d:ℤ):ℚ)/((n^2:ℕ):ℚ) := by simp [ratio]
  simpa only [Int.natAbs_natCast] using fraction (by positivity) q

theorem offset (n d C L : ℕ) (hn : 0<n) :
    (ratio n d).num.natAbs ≤ cap n d C L ∧ (ratio n d).den ≤ cap n d C L := by
  obtain ⟨u,v⟩ := ratio_bounds n d hn
  unfold cap
  exact ⟨u.trans ((show d ≤ n^C+2*d+1 by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))),
    v.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_left _
      (by positivity)))⟩

theorem grade_num (h : GradeLaw n d C (RationalStop.real b) rows)
    (i : S) (hi : i ∈ rows) : (b.grade i).num.natAbs ≤ n^C*rows.length := by
  let q := b.grade i
  have e : (q:ℝ)*(q.den:ℝ) = (q.num:ℝ) := by exact_mod_cast Rat.mul_den_eq_num q
  have a : |(q:ℝ)| ≤ (n:ℝ)^C := h.bound i hi
  have w := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) q.den)
  rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.den)] at w
  have z : |(q.num:ℝ)| ≤ (n:ℝ)^C*(q.den:ℝ) := by
    rw [←e,abs_mul]
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.den)] using w
  have z' : q.num.natAbs ≤ n^C*q.den := by
    have b : (q.num.natAbs:ℤ) ≤ ((n^C*q.den:ℕ):ℤ) := by
      rw [Int.natCast_natAbs];exact_mod_cast z
    exact_mod_cast b
  exact z'.trans (Nat.mul_le_mul_left _ (h.denominator i hi))

theorem score_formula (hn : 0<n) (b : Band S ℚ) (i : S) (v : Bool) (d : ℕ) :
    let q := b.grade i
    let den := q.den*n*b.τ
    let z := if v then q.num else -q.num
    Cutoff.score (b.z n) (ratio n d) v i =
      ((z*(n^2:ℕ) - (2*d*den:ℕ) : ℤ):ℚ) / ((den*n^2:ℕ):ℚ) := by
  let q := b.grade i
  have den := q.pos
  have pos := b.positive
  dsimp only
  change Cutoff.score (b.z n) (ratio n d) v i = _
  simp only [Cutoff.score,Cutoff.signed,Band.z,BlockVariance.scale,ratio]
  change (if v then 1/((n:ℚ)*b.τ)*q else -(1/((n:ℚ)*b.τ)*q)) - 2*((d:ℚ)/(n:ℚ)^2) =
    ((((if v then q.num else -q.num)*(n^2:ℕ) - (2*d*(q.den*n*b.τ):ℕ) : ℤ):ℚ) /
      ((q.den*n*b.τ*n^2:ℕ):ℚ))
  have h := Rat.mul_den_eq_num q
  cases v <;> simp only [Bool.false_eq_true,↓reduceIte] <;> push_cast <;> rw [←h] <;>
    field_simp


theorem limits (hn : 0<n) (h : GradeLaw n d C (RationalStop.real b) rows)
    (ht : b.τ ≤ C*n) (i : S) (hi : i ∈ rows) (v : Bool) :
    let z := Cutoff.score (b.z n) (ratio n d) v i
    let m := cap n d C rows.length
    z.num.natAbs ≤ m ∧ z.den ≤ m ∧
      (ratio n d).num.natAbs ≤ m ∧ (ratio n d).den ≤ m := by
  let q := b.grade i
  let D := q.den*n*b.τ
  let z := if v then q.num else -q.num
  let m := (rows.length+1)*n*(C*n+1)
  have dsmall : D ≤ m :=
    Nat.mul_le_mul (Nat.mul_le_mul_right n ((h.denominator i hi).trans (Nat.le_succ _)))
      (ht.trans (Nat.le_succ _))
  have lsmall : rows.length ≤ m := (Nat.le_succ _).trans
    ((Nat.le_mul_of_pos_right _ hn).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have zs : z.natAbs ≤ n^C*m := by
    apply le_trans _ (Nat.mul_le_mul_left _ lsmall)
    have l := grade_num h i hi
    cases v <;> simpa [z,q] using l
  have hd : 0 < D*n^2 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos q.pos hn) b.positive)
    (Nat.pow_pos hn)
  obtain ⟨u,w⟩ := fraction hd (score_formula hn b i v d)
  refine ⟨u.trans ?_,w.trans ?_,offset n d C rows.length hn⟩
  · apply (Int.natAbs_sub_le (z*(n^2:ℕ)) ((2*d*D:ℕ):ℤ)).trans
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    have a : 2*d*D ≤ 2*d*m*n^2 :=
      (Nat.mul_le_mul_left _ dsmall).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hn))
    apply (Nat.add_le_add (Nat.mul_le_mul_right _ zs) a).trans
    change n^C*m*n^2+2*d*m*n^2 ≤ (n^C+2*d+1)*(m*n^2)
    exact (le_of_eq (by ring : n^C*m*n^2+2*d*m*n^2 = (n^C+2*d)*(m*n^2))).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · exact (Nat.mul_le_mul_right _ dsmall).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end ThinMatmul.BudgetTransfer.RamScore
