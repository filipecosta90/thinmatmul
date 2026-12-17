import StoppedInput

/-! Normalize the finite grade distributions of the first map.
The same unscaled data control both signs of the exponential moment
and the pointwise score cap used in packet recovery. -/
namespace ThinMatmul.BudgetTransfer
open ShortListScale RealScores WindowPower WeightedScan GradedMoments

inductive GradeLaw {S : Type} (n d C : ℕ) (b : Band S ℝ) : List S → Prop where
  | zero (rows : List S) (h : ∀ i ∈ rows, b.grade i = 0) : GradeLaw n d C b rows
  | array (rows : List S) (digits : List (Digit ℝ))
      (few : digits.length ≤ n^C)
      (small : variance (digits.map Digit.bit) ≤ (d:ℝ)*(b.τ:ℝ)^2)
      (law : (rows.map b.grade).Perm (outcomes digits)) : GradeLaw n d C b rows
  | append {l r : List S} (hl : GradeLaw n d C b l) (hr : GradeLaw n d C b r) :
      GradeLaw n d C b (l++r)
  | perm {l r : List S} (h : GradeLaw n d C b l) (eq : l.Perm r) : GradeLaw n d C b r

variable {n d C : ℕ} {S : Type} {b : Band S ℝ} {rows : List S}

theorem outcome_bound (digits : List (Digit ℝ)) (x : ℝ) (hx : x ∈ outcomes digits) :
    |x| ≤ digits.length := by
  induction digits generalizing x with
  | nil => simp [outcomes] at hx; simp [hx]
  | cons a l ih =>
    obtain ⟨flag,_,hm⟩ := List.mem_flatMap.mp hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    have bit : |values a flag| ≤ 1 := by
      rw [abs_le]
      cases flag <;> simp only [values, Bool.false_eq_true, ↓reduceIte] <;>
        constructor <;> linarith [a.bit.lo,a.bit.hi]
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (abs_add_le _ _).trans (add_le_add (ih _ hy) bit)

theorem GradeLaw.bound (h : GradeLaw n d C b rows) (i : S) (hi : i ∈ rows) :
    |b.grade i| ≤ (n:ℝ)^C := by
  induction h with
  | zero l z => rw [z i hi,abs_zero]; positivity
  | array l digits few _ law =>
    have mem := law.mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩)
    exact (outcome_bound digits _ mem).trans (by exact_mod_cast few)
  | append _ _ left right => exact (List.mem_append.mp hi).elim left right
  | perm _ eq ih => exact ih (eq.mem_iff.mpr hi)

theorem GradeLaw.distributed (hn : 0 < n) (h : GradeLaw n d C b rows) :
    Distributed (b.z n) (Stage.rate n d) rows := by
  have gap : Stage.rate n d * (n:ℝ) * (n:ℝ) = d := by
    rw [Stage.rate,pow_two]
    exact BlockVariance.normalize_gap hn d
  induction h with
  | zero l z => exact .zero _ (fun i hi => by simp [Band.z,z i hi])
  | array l digits _ small law =>
    apply from_grades hn b.positive (BlockVariance.normalize hn b.positive) gap small
    have h := law.map (fun x => BlockVariance.scale ℝ n b.τ * x)
    rw [List.map_map] at h
    exact h
  | append _ _ left right => exact .append left right
  | perm _ eq ih => exact .perm ih eq

theorem grade_estimates (hn : 513 ≤ n) (hd : n ≤ d) (all : Schedule S)
    (bs : List (WindowPower.Band S ℝ)) (laws : ∀ b ∈ bs, GradeLaw n d C b all.entries) :
    let γ := Stage.rate n d
    let R := factor C (Φ n)*γ
    γ ≤ R ∧ WindowPower.Bounded bs n γ R ∧
      WindowPower.Moments bs all γ n RealScores.exponential := by
  intro γ R
  have hp : 0 < n := by omega
  have pn : 0 < (n:ℝ) := by exact_mod_cast hp
  have pos : 0 ≤ γ := by unfold γ Stage.rate; positivity
  refine ⟨le_mul_of_one_le_left pos (one (by positivity) _),?_,?_⟩
  · intro b hb sign i
    have pt : (1:ℝ) ≤ b.τ := by exact_mod_cast b.positive
    have pd : (n:ℝ) ≤ d := by exact_mod_cast hd
    have bound := (laws b hb).bound i (all.covers i)
    have poly : (n:ℝ)^C ≤ factor C (Φ n) := by
      simpa only [Nat.cast_pow] using Unpadded.polynomial hn (le_refl (n^C))
    have cap : |b.z n i| ≤ R := by
      calc
        _ = |b.grade i| / ((n:ℝ)*b.τ) := by
          rw [Band.z,BlockVariance.scale,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/((n:ℝ)*b.τ))]
          ring
        _ ≤ factor C (Φ n) / (n:ℝ) := div_le_div₀ nonneg (bound.trans poly) pn
          (le_mul_of_one_le_right pn.le pt)
        _ ≤ R := by
          unfold R γ Stage.rate
          rw [div_eq_mul_one_div]
          apply mul_le_mul_of_nonneg_left _ nonneg
          exact (div_le_div_iff₀ pn (by positivity)).mpr (by nlinarith)
    unfold Cutoff.score Cutoff.signed
    split <;> linarith [(abs_le.mp cap).1,(abs_le.mp cap).2]
  · exact fun b hb => signed_moment exponential localBounds pos ((laws b hb).distributed hp)

end ThinMatmul.BudgetTransfer
