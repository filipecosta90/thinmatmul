import IntegerChoiceBits
import TiltTrace

/-! An integer numerator u and denominator v stand for the normalized
second side ρ = u/v. The same integral choices work for every tilt. -/
set_option autoImplicit false
namespace ThinMatmul.IntegerChoice
open ThinMatmul.Dyadic (Pair level schedule)
open Population (ell r)
open RealScores (logarithm)
open ActualGains (pairs)
open TiltGains (law)
variable {u v n d M : ℕ}

def weights (u v : ℕ) : Bool → ℕ := fun i => if i then v-u else u

def binary (u v n : ℕ) :=
  (run [false,true] false v (weights u v) (schedule (level n) n)).pick

theorem ratio (hv : 0 < v) (hu : u ≤ v) :
    Law [false,true] v (weights u v) (law (u/v)) := by
  have p : 0 < (v:ℝ) := by positivity
  have a : (u:ℝ) ≤ v := by exact_mod_cast hu
  have b : (u:ℝ)/v ≤ 1 := (div_le_one p).mpr a
  have c : 0 ≤ (u:ℝ)/v := by positivity
  refine ⟨hv,?_,.inl rfl,by decide,by intro i; cases i <;> simp,?_,?_⟩
  · intro i
    cases i <;> simp [weights,law,Nat.cast_sub hu] <;> field_simp
  · simp [Gains.mass,law]
  intro i
  cases i <;> simp [law] <;> constructor <;> linarith

theorem thin_bits (hv : 0 < v) (hu : u ≤ v)
    (hn : 2 ≤ n) (hd : n*r n*ell n ≤ d)
    {l ps} (e : l++ps = pairs n) (i : Bool) :
    ((run [false,true] false v (weights u v) ps).num i).natAbs ≤ 2*v*2^(3*d) := by
  obtain ⟨a,b⟩ := stage (ratio hv hu) false hn hd e
  exact (b i).trans (Nat.mul_le_mul_left _ a)

theorem two (hv : 0 < v) (hu : u ≤ v) (hn : 2 ≤ n) :
    let z := law (u/v)
    let x := TiltGains.ideal (u/v) (binary u v n) (pairs n)
    let l := Dyadic.times ℝ (pairs n)
    (∀ j, Gains.Within (2+4*Gains.cubes l) (x.g j - z j*Gains.duration logarithm l)) ∧
    (∀ j k, j ≠ k → Gains.Within (10+1032*Gains.cubes l)
      (x.b j k - 2*z j*z k*Gains.duration logarithm l)) := by
  intro z x l
  have a := ratio hv hu
  obtain ⟨m,h⟩ := (whole a false hn).2.2 [] (pairs n) rfl
  change Gains.Invariant logarithm [false,true] z l x at h
  change Gains.Mesh l at m
  have c := h.control _ (by norm_num : (0:ℝ) ≤ 1/2) (Gains.mesh_half m)
  constructor
  · intro j
    have e := (h.linear j).add (c.abs j)
    rwa [sub_add_cancel,show 4*Gains.cubes l+4*(1/2) = 2+4*Gains.cubes l by ring] at e
  intro j k ne
  have e := (h.mixed j k ne).add (Gains.potential_bound a.law h.unit c j k)
  unfold Gains.residual at e
  rwa [sub_add_cancel,add_comm _ 10] at e

open TiltGains

theorem thin (hv : 0 < v) (hu : u ≤ v) (hn : 257 ≤ n) (hm : M^2 ≤ n) :
    ∀ s, near (u/v) n M s (binary u v n) := by
  let ρ := (u:ℝ)/v
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have h1 : ρ ≤ 1 := (div_le_one (by positivity : (0:ℝ)<v)).mpr (by exact_mod_cast hu)
  let z := binary u v n
  obtain ⟨path,mesh,len,dur,_,cube⟩ :=
    Dyadic.totals logarithm (show 2 ≤ n by omega)
  change Gains.duration logarithm (Dyadic.times ℝ (pairs n)) = _ at dur
  have unit := (ratio hv hu).law.unit
  obtain ⟨f,g⟩ := two hv hu (show 2 ≤ n by omega)
  intro s i
  obtain ⟨_,good,h⟩ := simulate hn hm hρ h1 s z (pairs n) path.valid mesh
  let a := actual n M s z (pairs n)
  let b := TiltGains.ideal ρ z (pairs n)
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
        change ActualGains.Good b at good
        cases j <;> constructor <;> linarith only [good.1,good.2.1,good.2.2]
      have off : |b.v j - law ρ j| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [unit j]
      have l := mul_le_mul_of_nonneg_left (abs_le.mp v).1 hs
      have u := mul_le_mul_of_nonneg_left (abs_le.mp v).2 hs
      have t : 0 ≤ (s:ℝ)*fraction n M := by positivity
      simp only [expected,target,abs_le]
      constructor <;> linarith [mul_le_mul_of_nonneg_left (abs_le.mp off).1 t,
        mul_le_mul_of_nonneg_left (abs_le.mp off).2 t]
  refine (abs_sub_le _ (expected ρ n M s b i) _).trans ((add_le_add sim small).trans ?_)
  linarith [show 0 ≤ (n:ℝ)*Population.r n by positivity]


theorem thin_trace (hv : 0 < v) (hu : u ≤ v) (hn : 257 ≤ n) (hm : M^2 ≤ n)
    (s : ℕ) (h : PackedHistory.History ((cfg n M (binary u v n)).run s)) :
    Balanced (u/v) ((cfg n M (binary u v n)).runTrace hn hm s h) :=
  of_near hn hm (thin hv hu hn hm s) h

end ThinMatmul.IntegerChoice
