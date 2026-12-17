import RationalStop
import SingleFactor

/-! Every finite grade distribution occurring in a seed has an exact
rational realization. Multiplying each bias by the number of letters in
its digit gives the number of true flags. The product of these denominators
is the number of assignments in that array, even with repeated values. -/
set_option autoImplicit false
namespace ThinMatmul.RationalStop
open WindowPower GradedMoments BudgetTransfer
variable {S : Type} {n d C I x y k m W : ℕ} {pad : ℝ}

structure Fraction where
  num : ℤ
  den : ℕ
  deriving Repr

def Fraction.read (q : Fraction) : ℚ := q.num / (q.den:ℚ)

def Fraction.Small (q : Fraction) (size height : ℕ) : Prop :=
  0 < q.den ∧ q.den ≤ size ∧ q.num.natAbs ≤ q.den*height

theorem scaled (digits : List (Digit ℝ)) (v : ℝ) (hv : v ∈ outcomes digits) :
    ∃ a : ℤ, ((outcomes digits).length:ℝ)*v = a := by
  induction digits generalizing v with
  | nil =>
    simp [outcomes] at hv
    exact ⟨0,by simp [hv]⟩
  | cons r rs ih =>
    obtain ⟨flag,_,h⟩ := List.mem_flatMap.mp hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,ha⟩ := ih w hw
    have eq : ∃ b : ℤ, (r.letters.length:ℝ)*values r flag = b := by
      cases flag with
      | false => exact ⟨-(r.letters.countP id : ℤ),by simp [values,r.balance]⟩
      | true => exact ⟨(r.letters.length : ℤ)-r.letters.countP id,
          by simp [values,mul_sub,r.balance]⟩
    obtain ⟨b,hb⟩ := eq
    refine ⟨(r.letters.length:ℤ)*a+(outcomes rs).length*b,?_⟩
    rw [outcomes_size]
    push_cast
    rw [←ha,←hb]
    ring

theorem narrow {v : ℝ} {q H : ℕ} {a : ℤ} (p : 0 < q)
    (h : (q:ℝ)*v = a) (e : |v| ≤ H) :
    ((Fraction.mk a q).read:ℝ) = v ∧ a.natAbs ≤ q*H := by
  constructor
  · rw [Fraction.read,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,← h,mul_comm,
      mul_div_cancel_right₀ _ (by positivity)]
  · have hi := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) q)
    rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q),←abs_mul,h] at hi
    rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)] at hi
    have hi' : |a| ≤ ((q*H:ℕ):ℤ) := by exact_mod_cast hi
    rw [Int.abs_eq_natAbs] at hi'
    exact Int.ofNat_le.mp hi'

theorem finite_score {b : Band S ℝ} {rows : List S}
    (g : GradeLaw n d C b rows) (i : S) (hi : i ∈ rows) :
    ∃ z : Fraction, z.Small rows.length (n^C) ∧ (z.read:ℝ) = b.grade i := by
  induction g with
  | zero l z =>
    exact ⟨⟨0,1⟩,⟨by decide,List.length_pos_of_mem hi,by simp⟩,by simp [Fraction.read,z i hi]⟩
  | array l digits few _ law =>
    have hit := law.mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩)
    obtain ⟨a,e⟩ := scaled digits _ hit
    have bnd : |b.grade i| ≤ ((n^C:ℕ):ℝ) :=
      (outcome_bound digits _ hit).trans (Nat.cast_le.mpr few)
    have p := List.length_pos_of_mem hit
    obtain ⟨v,h⟩ := narrow p e bnd
    exact ⟨⟨a,_⟩,⟨p,by simpa using law.length_eq.symm.le,h⟩,v⟩
  | append _ _ l r =>
    rcases List.mem_append.mp hi with hi|hi
    · obtain ⟨a,⟨p,q,h⟩,e⟩ := l hi
      exact ⟨a,⟨p,by rw [List.length_append]; exact q.trans (Nat.le_add_right ..),h⟩,e⟩
    · obtain ⟨a,⟨p,q,h⟩,e⟩ := r hi
      exact ⟨a,⟨p,by rw [List.length_append]; exact q.trans (Nat.le_add_left ..),h⟩,e⟩
  | perm _ eq ih =>
    rw [←eq.length_eq]
    exact ih (eq.mem_iff.mpr hi)

/-- Integer representation of one interval, independent of real arithmetic. -/
structure Interval (S : Type) where
  lo : ℕ
  hi : ℕ
  τ : ℕ
  positive : 0 < τ
  grade : S → Fraction
  charge : ℕ → Bool

def Interval.read (b : Interval S) : Band S ℚ :=
  ⟨b.lo,b.hi,b.τ,b.positive,fun s => (b.grade s).read,b.charge⟩

def Fits (bs : List (Interval S)) (size height : ℕ) :=
  ∀ b ∈ bs, ∀ i, (b.grade i).Small size height

theorem representation (s : Schedule S) (bs : List (Band S ℝ))
    (g : ∀ b ∈ bs, GradeLaw n d C b s.entries) :
    ∃ l : List (Interval S), Fits l s.size (n^C) ∧ bs = (l.map Interval.read).map real := by
  induction bs with
  | nil => exact ⟨[],by simp [Fits],rfl⟩
  | cons b bs ih =>
    obtain ⟨l,h,e⟩ := ih (fun b hb => g b (List.mem_cons_of_mem _ hb))
    have first (i : S) := finite_score (g b List.mem_cons_self) i (s.covers i)
    let a : Interval S := ⟨b.lo,b.hi,b.τ,b.positive,fun i => (first i).choose,b.charge⟩
    refine ⟨a::l,?_,?_⟩
    · intro c hc i
      rcases List.mem_cons.mp hc with rfl | ht
      · exact (first i).choose_spec.1
      exact h _ ht i
    · have eq : real a.read = b := by
        have scores : (fun i => ((a.grade i).read:ℝ)) = b.grade :=
          funext fun i => (first i).choose_spec.2
        change Band.mk b.lo b.hi b.τ b.positive (fun i => ((a.grade i).read:ℝ)) b.charge = b
        rw [scores]
      rw [List.map_cons,List.map_cons,eq,e]

theorem seed (a : Seed n d I x y k C m W pad) :
    ∃ bs : List (Band a.S ℚ), a.bands = bs.map real := by
  obtain ⟨l,_,e⟩ := representation a.layout.slots a.bands a.grades
  exact ⟨l.map Interval.read,e⟩

end ThinMatmul.RationalStop
