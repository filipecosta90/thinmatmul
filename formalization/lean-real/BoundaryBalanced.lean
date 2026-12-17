import BoundaryMean

/-! There is one dyadic schedule which works simultaneously for
all sampling biases in the interval from one half to three quarters. -/


set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
namespace ThinMatmul.Border.Tail
open Real
noncomputable section
variable {l : List Move} {F G : Test}
variable {f x y t b m : ℝ}
open Gains (A B)
open RealScores (logarithm)
open TiltGains (law)
variable {ρ : ℝ} {s : Gains.State Bool ℝ}

open ActualGains (pairs)
variable {n : ℕ}

def target (n : ℕ) (ρ f : ℝ) : Mark → ℝ
  | none => f*(2*ρ*(1-ρ)*(n*Real.log 2))
  | some i => law ρ i*(n*Real.log 2)

def Chosen (n : ℕ) (ρ : ℝ) (a : Jobs) :=
  a.map Prod.fst = Dyadic.times ℝ (pairs n) ∧
    (∀ j, |(plan ρ a).g j - law ρ j*(n*Real.log 2)| ≤ 14) ∧
    |(plan ρ a).b false true - 2*ρ*(1-ρ)*(n*Real.log 2)| ≤ 3106

theorem unit (low : 0 ≤ ρ) (high : ρ ≤ 1) (j : Bool) :
    0 ≤ law ρ j ∧ law ρ j ≤ 1 := by cases j <;> simp [law] <;> constructor <;> linarith

theorem choose (hn : 2 ≤ n) (low : 0 ≤ ρ) (high : ρ ≤ 1) :
    ∃ a : Jobs, Chosen n ρ a := by
  obtain ⟨_,mesh,_,dur,_,cube⟩ := Dyadic.totals logarithm hn
  have w : Gains.Law [false,true] (law ρ) := by
    refine ⟨.inl rfl,by simp,by intro i; cases i <;> simp,?_,unit low high⟩
    simp [Gains.mass,law]
  obtain ⟨a,h,u,v⟩ := Gains.balancing logarithm w mesh
  refine ⟨a,h,?_,?_⟩
  · intro j
    have p := u j
    rw [dur] at p
    change Gains.Within (2+4*Gains.cubes (Dyadic.times ℝ (pairs n)))
      ((plan ρ a).g j - law ρ j*(n*Real.log 2)) at p
    rw [abs_le]
    change Gains.cubes (Dyadic.times ℝ (pairs n)) ≤ 3 at cube
    constructor <;> linarith only [p.1,p.2,cube]
  · have p := v false true (by decide)
    rw [dur] at p
    change Gains.Within (10+1032*Gains.cubes (Dyadic.times ℝ (pairs n)))
      ((plan ρ a).b false true - 2*ρ*(1-ρ)*(n*Real.log 2)) at p
    rw [abs_le]
    change Gains.cubes (Dyadic.times ℝ (pairs n)) ≤ 3 at cube
    constructor <;> linarith only [p.1,p.2,cube]

theorem Chosen.quota_bound {a : Jobs} (z : Chosen n ρ a) (low : 0 ≤ ρ) (high : ρ ≤ 1)
    (hf : Range f) (w : ActualGains.Good (plan ρ a)) (i : Mark) :
    |quota f ρ (plan ρ a) i - target n ρ f i| ≤ 3106 := by
  have p : 0 ≤ f := by linarith [hf.1]
  cases i with
  | none =>
    rw [quota,target,← mul_sub,abs_mul,abs_of_nonneg p]
    exact (mul_le_mul_of_nonneg_left z.2.2 p).trans (by linarith [hf.2])
  | some j =>
    have r : 0 ≤ (plan ρ a).v j ∧ (plan ρ a).v j ≤ 1 := by
      cases j <;> constructor <;> linarith only [w.1,w.2.1,w.2.2]
    have off : |(plan ρ a).v j-law ρ j| ≤ 1 := by
      rw [abs_le];constructor <;> linarith [unit low high j]
    have u := abs_le.mp (z.2.1 j)
    rw [quota,target,abs_le]
    constructor <;> linarith [hf.2,mul_le_mul_of_nonneg_left (abs_le.mp off).1 p,
      mul_le_mul_of_nonneg_left (abs_le.mp off).2 p]

theorem Chosen.cost {a : Jobs} (z : Chosen n ρ a) (hn : 2 ≤ n) :
    seconds a ≤ 2+2*Real.sqrt n := by
  obtain ⟨_,_,_,_,sq,_⟩ := Dyadic.totals logarithm hn
  have size : (Population.r n:ℝ)^2 ≤ 4*n := by
    exact_mod_cast (Dyadic.level_bounds hn).2.le
  have w : seconds a = Dyadic.moment ℝ false (pairs n) := by
    calc
      _ = ((a.map Prod.fst).map fun x => x*x).sum := by simp [seconds,Function.comp_def,pow_two]
      _ = _ := by rw [z.1];simp [Dyadic.times,Dyadic.moment,Dyadic.weight,Function.comp_def]
  rw [w]
  have bound : (Population.r n:ℝ) ≤ 2*Real.sqrt n := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),Real.sqrt_nonneg n]
  exact sq.trans (add_le_add_right bound _)

end
end ThinMatmul.Border.Tail
