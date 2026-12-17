import TiltRates

/-! Rounded gains for arbitrary leg weights and integer tilt. -/

set_option autoImplicit false

namespace ThinMatmul.TiltGains
open RunClock RealScores
open ThinMatmul.Dyadic (Pair frac)
open Gains (bit step A B)
open ActualGains (time score coord total Good choices pairs)
noncomputable section

variable {n M s : ℕ} {ρ : ℝ} {p : Pair} {z : Pair → Bool}

def law (ρ : ℝ) (i : Bool) : ℝ := if i then 1 - ρ else ρ

private theorem unit (hρ : 0 ≤ ρ) (h1 : ρ ≤ 1) (i : Bool) :
    0 ≤ law ρ i ∧ law ρ i ≤ 1 := by
  cases i <;> simp [law] <;> constructor <;> linarith

def mix (n M : ℕ) (z : Pair → Bool) (p : Pair) (c : Counts) : ℝ :=
  score p * coord (mid n M z p c) (!(z p))

def debt (n M : ℕ) (c : Counts) (v : Bool → ℝ) := diff n M c v false + diff n M c v true

theorem debt_nonneg (n M : ℕ) (c : Counts) (v : Bool → ℝ) : 0 ≤ debt n M c v :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

private theorem mix_error (hn : 257 ≤ n) (hm : M^2 ≤ n) (hp : p.Valid) (c : Counts)
    (v : Bool → ℝ) (ht : 0 < time p) (hu : 2*time p ≤ 1) (hf : Gains.Fine (time p)) :
    |mix n M z p c - total c * fraction n M*time p*v (!(z p))| ≤
      1 + total c * (5*(time p)^3 + 4*tilt n M*(time p)^2) + time p*debt n M c v := by
  let j := !(z p)
  have b : diff n M c v j ≤ debt n M c v := by
    unfold debt
    cases j
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  have r : (coord c j:ℝ) ≤ total c := by
    exact_mod_cast (show coord c j ≤ total c by unfold total coord; split <;> omega)
  obtain ⟨f,g⟩ := accuracy hn hm ht hu hf
  have l := mul_le_mul f (first (z := z) hn hm hp c j) (abs_nonneg _) (by positivity)
  have k := mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α := ℝ) (coord c j))
  have e := mul_le_mul_of_nonneg_left b ht.le
  rw [← abs_mul] at l
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (coord c j))] at k
  rw [← abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (coord c j))] at k
  have nn := (narrow hn hm).1
  have h := mul_le_mul_of_nonneg_left r (show 0 ≤ 5*(time p)^3 + 4*tilt n M*(time p)^2 by positivity)
  change |step logarithm (time p)*coord (mid n M z p c) j - total c * fraction n M*time p*v j| ≤ _
  have w := abs_le.mp b
  rw [abs_le]
  constructor <;> linarith [abs_le.mp l,abs_le.mp k,mul_le_mul_of_nonneg_left w.1 ht.le,
    mul_le_mul_of_nonneg_left w.2 ht.le]

/-- none denotes YZ. The two other scores are XY and XZ. -/
def earn (n M : ℕ) (z : Pair → Bool) (p : Pair) (c : Counts) : Option Bool → ℝ
  | none => mix n M z p c
  | some j => if z p = j then total c * score p - mix n M z p c else mix n M z p c

structure Account where
  count : Counts
  gain : Option Bool → ℝ

def visit (n M : ℕ) (z : Pair → Bool) (p : Pair) (a : Account) : Account :=
  ⟨(cfg n M z).advance p a.count,fun i => a.gain i + earn n M z p a.count i⟩

/-- Dyadic.schedule stores the last visit at the head. -/
def actual (n M s : ℕ) (z : Pair → Bool) (ps : List Pair) :=
  ps.foldr (visit n M z) (⟨⟨s,0,0⟩,fun _ => 0⟩ : Account)

abbrev ideal (ρ : ℝ) (z : Pair → Bool) (ps : List Pair) := Gains.evaluate logarithm (law ρ) (choices z ps)

def expected (ρ : ℝ) (n M s : ℕ) (a : Gains.State Bool ℝ) : Option Bool → ℝ
  | none => s * fraction n M * a.b false true
  | some j => s * a.g j - s * fraction n M * (a.v j - law ρ j)

theorem good_next {a : Gains.State Bool ℝ} (h : Good a) {t : ℝ} (ht : 0 < t)
    (hu : 2*t ≤ 1) (i : Bool) : Good (Gains.next logarithm (law ρ) a t i) := by
  have f := mul_nonneg (show 0 ≤ 1-t by linarith) h.2.1
  have g := mul_nonneg (show 0 ≤ 1-t by linarith) h.2.2
  have e := congrArg (fun x => (1-t)*x) h.1
  cases i <;> simp [Good,Gains.next,Gains.update,Gains.bit] <;> constructor <;>
    first | linarith | constructor <;> linarith

private theorem inc {a : Gains.State Bool ℝ} (h : Good a) {c : Counts}
    (e : total c = s) (i : Option Bool) :
    |earn n M z p c i - (expected ρ n M s (Gains.next logarithm (law ρ) a (time p) (z p)) i -
      expected ρ n M s a i)| = |mix n M z p c - total c * fraction n M*time p*a.v (!(z p))| := by
  cases i with
  | none =>
    simp only [earn,expected,Gains.next,e]
    congr 1
    cases z p <;> simp [Gains.bit] <;> ring
  | some j =>
    simp only [earn,expected,Gains.next,Gains.update,e]
    have w := h.1
    cases j <;> cases z p <;> simp [Gains.bit,score] <;>
      first | (congr 1; ring1) | (rw [← abs_neg (mix n M z p c - _)]; congr 1; linarith [congrArg (fun x => (s:ℝ)*fraction n M*time p*x) w])


/-- Telescoping the distance to the balanced trajectory pays for
rounding at most seven times per visit, independently of population. -/
theorem simulate (hn : 257 ≤ n) (hm : M^2 ≤ n) (hρ : 0 ≤ ρ) (h1 : ρ ≤ 1) (s : ℕ) (z : Pair → Bool) (ps : List Pair)
    (valid : ∀ p ∈ ps, p.Valid) (mesh : Gains.Mesh (Dyadic.times ℝ ps)) :
    let a := actual n M s z ps
    let b := ideal ρ z ps
    total a.count = s ∧ Good b ∧
    ∀ i, |a.gain i - expected ρ n M s b i| + debt n M a.count b.v ≤
      s * fraction n M + 7*ps.length + 5*s*Gains.cubes (Dyadic.times ℝ ps) +
        4*tilt n M*s*Dyadic.moment ℝ false ps := by
  induction ps with
  | nil =>
    have f := (fraction_bounds hn hm).1
    have g : 0 ≤ 1-ρ := by linarith
    have gf : 0 ≤ (s:ℝ)*fraction n M*ρ := by positivity
    have gg : 0 ≤ (s:ℝ)*fraction n M*(1-ρ) := by positivity
    refine ⟨rfl,by simp [ideal,choices,Gains.evaluate,Gains.initial,Good,law,hρ,h1],?_⟩
    intro i
    cases i <;> simp [actual,ideal,choices,Gains.evaluate,Gains.initial,expected,
      debt,diff,total,coord,Gains.cubes,Dyadic.times,Dyadic.moment,law,abs_of_nonneg gf,
      abs_of_nonneg gg] <;> linarith
  | cons p ps ih =>
    cases mesh with
    | cons h ht hu hf _ =>
      obtain ⟨e,g,b⟩ := ih (fun q hq => valid q (List.mem_cons_of_mem p hq)) h
      let a := actual n M s z ps
      let x := ideal ρ z ps
      let y := Gains.next logarithm (law ρ) x (time p) (z p)
      have hp := valid p List.mem_cons_self
      have d : debt n M ((cfg n M z).advance p a.count) y.v ≤
          (1-time p)*debt n M a.count x.v + 6 := by
        unfold debt
        dsimp only [y,Gains.next]
        linarith only [track (z := z) hn hm hp a.count false x.v ht hu,
          track (z := z) hn hm hp a.count true x.v ht hu]
      refine ⟨(advance_total _ _).trans e,good_next (ρ:=ρ) g ht hu _,?_⟩
      intro i
      have l := mix_error (z := z) hn hm hp a.count x.v ht hu hf
      rw [← inc (n := n) (ρ := ρ) g e i,e] at l
      have v : |a.gain i + earn n M z p a.count i - expected ρ n M s y i| ≤
          |a.gain i - expected ρ n M s x i| + |earn n M z p a.count i -
            (expected ρ n M s y i - expected ρ n M s x i)| := by
        rw [show a.gain i + earn n M z p a.count i - expected ρ n M s y i =
            a.gain i - expected ρ n M s x i + (earn n M z p a.count i -
              (expected ρ n M s y i - expected ρ n M s x i)) by ring]
        exact abs_add_le _ _
      change |a.gain i + earn n M z p a.count i - expected ρ n M s y i| +
        debt n M ((cfg n M z).advance p a.count) y.v ≤ _
      rw [List.length_cons,Nat.cast_add,Nat.cast_one,show
        Gains.cubes (Dyadic.times ℝ (p::ps)) = (time p)^3 +
        Gains.cubes (Dyadic.times ℝ ps) by simp [Gains.cubes,Dyadic.times,time],
        show Dyadic.moment ℝ false (p::ps) = (time p)^2 + Dyadic.moment ℝ false ps
          by simp [Dyadic.moment,Dyadic.weight,time,pow_two]]
      linarith only [v,d,l,b i]


private theorem make (ps : List Pair) (xs : List (ℝ × Bool)) (nd : ps.Nodup)
    (h : xs.map Prod.fst = Dyadic.times ℝ ps) : ∃ z, choices z ps = xs := by
  induction ps generalizing xs with
  | nil =>
    obtain rfl := List.map_eq_nil_iff.mp h
    exact ⟨fun _ => false,rfl⟩
  | cons p ps ih =>
    cases xs with
    | nil => simp [Dyadic.times] at h
    | cons ti xs =>
      obtain ⟨t,i⟩ := ti
      obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
      simp only [List.map_cons,Dyadic.times,List.cons.injEq] at h
      obtain ⟨z,rfl⟩ := ih xs nd h.2
      refine ⟨fun q => if q = p then i else z q,?_⟩
      simp only [choices,List.map_cons,↓reduceIte,h.1]
      congr 1
      apply List.map_congr_left
      intro q hq
      have : q ≠ p := by rintro rfl; contradiction
      simp [this]

private theorem nd (n : ℕ) : (pairs n).Nodup := by
  have eq := RunClock.no_repeat (Dyadic.level n) 0 n
  rw [SharpGains.itinerary_eq,List.nodup_reverse] at eq
  exact eq


private theorem simplex (hρ : 0 ≤ ρ) (h1 : ρ ≤ 1) : Gains.Law [false,true] (law ρ) := by
  refine ⟨.inl rfl,by simp,by intro i; cases i <;> simp,?_,unit hρ h1⟩
  simp [Gains.mass,law]

def target (ρ : ℝ) (n M s : ℕ) : Option Bool → ℝ
  | none => s * fraction n M * (2*ρ*(1-ρ)*(n*Real.log 2))
  | some j => s * (law ρ j*(n*Real.log 2))

def near (ρ : ℝ) (n M s : ℕ) (z : Pair → Bool) : Prop :=
  ∀ i, |(actual n M s z (pairs n)).gain i - target ρ n M s i| ≤
    2000*((s:ℝ)+n*Population.r n)

theorem tilt_moment (hn : 257 ≤ n) (hm : M^2 ≤ n) :
    tilt n M * Dyadic.moment ℝ false (pairs n) ≤ 3 := by
  obtain ⟨_,_,_,_,sq,_⟩ := Dyadic.totals logarithm (show 2 ≤ n by omega)
  have bound : ((Population.r n:ℝ))^2 ≤ 4*n := by
    exact_mod_cast (Dyadic.level_bounds (show 2 ≤ n by omega)).2.le
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have m2 : (M:ℝ)^2 ≤ n := by exact_mod_cast hm
  have prod : tilt n M * Population.r n ≤ 2 := by
    rw [tilt,div_mul_eq_mul_div, div_le_iff₀ hp]
    nlinarith [sq_nonneg (2*(M:ℝ)-Population.r n)]
  have h := mul_le_mul_of_nonneg_left sq (narrow hn hm).1
  change tilt n M * Dyadic.moment ℝ false (pairs n) ≤ tilt n M * (2+(Population.r n:ℝ)) at h
  linarith [(narrow hn hm).2]

/-- One choice of the legs handles every population, with constants
uniform over all tilt and aspect-ratio parameters. -/
theorem balanced (hn : 257 ≤ n) (hm : M^2 ≤ n) (hρ : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ∃ z, ∀ s, near ρ n M s z := by
  obtain ⟨path,mesh,len,dur,_,cube⟩ :=
    Dyadic.totals logarithm (show 2 ≤ n by omega)
  obtain ⟨xs,r,f,g⟩ := Gains.balancing logarithm (simplex hρ h1) mesh
  obtain ⟨z,rfl⟩ := make _ xs (nd n) r
  refine ⟨z,fun s i => ?_⟩
  obtain ⟨_,good,h⟩ := simulate hn hm hρ h1 s z (pairs n) path.valid mesh
  let a := actual n M s z (pairs n)
  let b := ideal ρ z (pairs n)
  have hs := Nat.cast_nonneg (α := ℝ) s
  have hr := Nat.cast_nonneg (α := ℝ) (Population.r n)
  have length : ((pairs n).length:ℝ) ≤ n * (Population.r n:ℝ) := by exact_mod_cast len
  have cu : Gains.cubes (Dyadic.times ℝ (pairs n)) ≤ 3 := cube
  obtain ⟨hf,hf'⟩ := fraction_bounds hn hm
  have upper := mul_le_mul_of_nonneg_left hf' hs
  have sim : |a.gain i - expected ρ n M s b i| ≤ 28*s + 7*n*Population.r n := by
    have c := mul_le_mul_of_nonneg_left cu (show 0 ≤ 5*(s:ℝ) by positivity)
    have d := mul_le_mul_of_nonneg_left (tilt_moment hn hm) hs
    linarith only [h i,debt_nonneg n M a.count b.v,c,length,hs,upper,d]
  have small : |expected ρ n M s b i - target ρ n M s i| ≤ 1750*s := by
    cases i with
    | none =>
      have hg := g false true (by decide)
      rw [dur] at hg
      have v : |b.b false true - 2*ρ*(1-ρ)*(n*Real.log 2)| ≤ 3106 := by
        change Gains.Within (10+1032*Gains.cubes (Dyadic.times ℝ (pairs n)))
          (b.b false true - 2*ρ*(1-ρ)*(n*Real.log 2)) at hg
        rw [abs_le]
        constructor <;> linarith only [hg.1,hg.2,cu]
      rw [expected,target,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (s:ℝ)*fraction n M)]
      exact (mul_le_mul_of_nonneg_left v (by positivity)).trans (by linarith)
    | some j =>
      have hj := f j
      rw [dur] at hj
      have v : |b.g j - law ρ j*(n*Real.log 2)| ≤ 14 := by
        change Gains.Within (2+4*Gains.cubes (Dyadic.times ℝ (pairs n)))
          (b.g j - law ρ j*(n*Real.log 2)) at hj
        rw [abs_le]
        constructor <;> linarith only [hj.1,hj.2,cu]
      have range : 0 ≤ b.v j ∧ b.v j ≤ 1 := by
        change Good b at good
        cases j <;> constructor <;> linarith only [good.1,good.2.1,good.2.2]
      have off : |b.v j - law ρ j| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [unit hρ h1 j]
      have l := mul_le_mul_of_nonneg_left (abs_le.mp v).1 hs
      have u := mul_le_mul_of_nonneg_left (abs_le.mp v).2 hs
      have t : 0 ≤ (s:ℝ)*fraction n M := by positivity
      simp only [expected,target,abs_le]
      constructor <;> linarith [mul_le_mul_of_nonneg_left (abs_le.mp off).1 t,
        mul_le_mul_of_nonneg_left (abs_le.mp off).2 t]
  refine (abs_sub_le _ (expected ρ n M s b i) _).trans ((add_le_add sim small).trans ?_)
  linarith [show 0 ≤ (n:ℝ)*Population.r n by positivity]

end
end ThinMatmul.TiltGains
