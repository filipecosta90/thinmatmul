import BoundaryBalanced
import TiltTrace

/-! One dyadic choice serves both the single-root laws and the rounded
populations. Its proof uses the actual reverse-chronological pair list. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

namespace ThinMatmul.Border.Tail
open RealScores (logarithm)
open ActualGains (choices pairs Good)
open TiltGains (cfg law tilt fraction actual expected ideal)
open PackedHistory (History)
noncomputable section
variable {n M : ℕ} {ρ : ℝ} {z : Dyadic.Pair → Bool}

/-- Each distinct visit receives the prescribed second leg. -/
private theorem assign (ps : List Dyadic.Pair) (a : Jobs) (nd : ps.Nodup)
    (h : a.map Prod.fst = Dyadic.times ℝ ps) : ∃ z, choices z ps = a := by
  induction ps generalizing a with
  | nil =>
    obtain rfl := List.map_eq_nil_iff.mp h
    exact ⟨fun _ => false,rfl⟩
  | cons p ps ih =>
    cases a with
    | nil => simp [Dyadic.times] at h
    | cons ti a =>
      obtain ⟨t,i⟩ := ti
      obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
      simp only [List.map_cons,Dyadic.times,List.cons.injEq] at h
      obtain ⟨z,rfl⟩ := ih a nd h.2
      refine ⟨fun q => if q = p then i else z q,?_⟩
      simp only [choices,List.map_cons,↓reduceIte,h.1]
      congr 1
      apply List.map_congr_left
      intro q hq
      have : q ≠ p := by rintro rfl; contradiction
      simp [this]

theorem indexed (hn : 2≤n) (low : 0≤ρ) (high : ρ≤1) :
    ∃ z, Chosen n ρ (choices z (pairs n)) := by
  obtain ⟨a,h⟩ := choose hn low high
  have nd := RunClock.no_repeat (Dyadic.level n) 0 n
  rw [SharpGains.itinerary_eq,List.nodup_reverse] at nd
  obtain ⟨z,rfl⟩ := assign _ a nd h.1
  exact ⟨z,h⟩

theorem Chosen.near (ch : Chosen n ρ (choices z (pairs n)))
    (hn : 257 ≤ n) (hm : M^2 ≤ n) (low : 0≤ρ) (high : ρ≤1) (s : ℕ) :
    TiltGains.near ρ n M s z := by
  intro i
  obtain ⟨path,mesh,len,_,_,cube⟩ :=
    Dyadic.totals logarithm (show 2 ≤ n by omega)
  obtain ⟨_,good,h⟩ := TiltGains.simulate hn hm low high s z (pairs n) path.valid mesh
  let a := actual n M s z (pairs n)
  let b := ideal ρ z (pairs n)
  have hs := Nat.cast_nonneg (α := ℝ) s
  have hr := Nat.cast_nonneg (α := ℝ) (Population.r n)
  have length : ((pairs n).length:ℝ) ≤ n * (Population.r n:ℝ) := by exact_mod_cast len
  have cu : Gains.cubes (Dyadic.times ℝ (pairs n)) ≤ 3 := cube
  obtain ⟨hf,hf'⟩ := TiltGains.fraction_bounds hn hm
  have upper := mul_le_mul_of_nonneg_left hf' hs
  have sim : |a.gain i - expected ρ n M s b i| ≤ 28*s + 7*n*Population.r n := by
    have c := mul_le_mul_of_nonneg_left cu (show 0 ≤ 5*(s:ℝ) by positivity)
    have d := mul_le_mul_of_nonneg_left (TiltGains.tilt_moment hn hm) hs
    linarith only [h i,TiltGains.debt_nonneg n M a.count b.v,c,length,hs,upper,d]
  have small : |expected ρ n M s b i - TiltGains.target ρ n M s i| ≤ 1750*s := by
    cases i with
    | none =>
      have v : |b.b false true - 2*ρ*(1-ρ)*(n*Real.log 2)| ≤ 3106 := ch.2.2
      rw [expected,TiltGains.target,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (s:ℝ)*fraction n M)]
      exact (mul_le_mul_of_nonneg_left v (by positivity)).trans (by linarith)
    | some j =>
      have v : |b.g j - law ρ j*(n*Real.log 2)| ≤ 14 := ch.2.1 j
      have range : 0 ≤ b.v j ∧ b.v j ≤ 1 := by
        change ActualGains.Good b at good
        cases j <;> constructor <;> linarith only [good.1,good.2.1,good.2.2]
      have off : |b.v j - law ρ j| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [unit low high j]
      have l := mul_le_mul_of_nonneg_left (abs_le.mp v).1 hs
      have u := mul_le_mul_of_nonneg_left (abs_le.mp v).2 hs
      have t : 0 ≤ (s:ℝ)*fraction n M := by positivity
      simp only [expected,TiltGains.target,abs_le]
      constructor <;> linarith [mul_le_mul_of_nonneg_left (abs_le.mp off).1 t,
        mul_le_mul_of_nonneg_left (abs_le.mp off).2 t]
  refine (abs_sub_le _ (expected ρ n M s b i) _).trans ((add_le_add sim small).trans ?_)
  linarith [show 0 ≤ (n:ℝ)*Population.r n by positivity]

theorem Chosen.scored (ch : Chosen n ρ (choices z (pairs n)))
    (hn : 257≤n) (hm : M^2≤n) (low : 0≤ρ) (high : ρ≤1)
    (s : ℕ) (v : History ((cfg n M z).run s)) :
    TiltGains.Balanced ρ ((cfg n M z).runTrace hn hm s v) :=
  TiltGains.of_near hn hm (ch.near hn hm low high s) v

theorem shared (hn : 257≤n) (low : 0≤ρ) (high : ρ≤1) :
    ∃ z, Chosen n ρ (choices z (pairs n)) ∧
      ∀ s (v : History ((cfg n 0 z).run s)),
        TiltGains.Balanced ρ ((cfg n 0 z).runTrace hn (by simp) s v) := by
  obtain ⟨z,ch⟩ := indexed (by omega : 2≤n) low high
  exact ⟨z,ch,ch.scored hn (by simp) low high⟩

theorem half_fraction (n : ℕ) : fraction n 0 = 1/2 := by simp [fraction,tilt]

/-- XZ, XY and YZ in the order of the gains lemma. -/
theorem Chosen.batch (ch : Chosen n ρ (choices z (pairs n)))
    (hn : 257≤n) (low : 0≤ρ) (high : ρ≤1)
    (s : ℕ) (v : History ((cfg n 0 z).run s)) :
    let a := (cfg n 0 z).runTrace hn (by simp) s v
    let scale := (s:ℝ)*n*Real.log 2
    let err := 2000*((s:ℝ)+n*Population.r n)
    |TiltGains.onTrace 1 a - scale*(1-ρ)| ≤ err ∧
    |TiltGains.onTrace 2 a - scale*ρ| ≤ err ∧
    |TiltGains.onTrace 0 a - scale*(ρ*(1-ρ))| ≤ err := by
  dsimp only
  have h := ch.scored hn (by simp : (0:ℕ)^2≤n) low high s v
  have h₁ := h 1
  have h₂ := h 2
  have h₀ := h 0
  simp [TiltGains.rate] at h₁ h₂ h₀
  refine ⟨?_,?_,?_⟩
  · rw [show (s:ℝ)*n*Real.log 2*(1-ρ) = (1-ρ)*n*s*Real.log 2 by ring]
    exact h₁
  · rw [show (s:ℝ)*n*Real.log 2*ρ = ρ*n*s*Real.log 2 by ring]
    exact h₂
  rw [show (s:ℝ)*n*Real.log 2*(ρ*(1-ρ)) = ρ*(1-ρ)*n*s*Real.log 2 by ring]
  exact h₀

end
end ThinMatmul.Border.Tail
