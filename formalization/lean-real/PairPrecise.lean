import BoundaryBalanced
import TiltRates

/-! A cubic quadrature error at zero bias, and a quadratic correction
proportional to the bias. Both constants hold for the same schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 5000
namespace ThinMatmul.Border.Tail
open Real
open Gains (A A₀)
open RealScores (logarithm)
noncomputable section
variable {n : ℕ} {ρ f t : ℝ} {s : Gains.State Bool ℝ}

private theorem precise_clock (ht : 0 < t) (hu : 2*t ≤ 1) (fine : Gains.Fine t)
    (hf : Range f) :
    |(1-A t f)*time t-t| ≤ 5*t^3 + 4*(f-1/2)*t^2 := by
  obtain ⟨h,ordinary⟩ := TiltGains.accuracy (n:=257) (M:=0) le_rfl (by decide) ht hu fine
  simp only [TiltGains.fraction,TiltGains.tilt,Nat.cast_zero,zero_div,add_zero,
    mul_zero,zero_mul,(reference t).1] at ordinary
  have p : 0 < f := by linarith [hf.1]
  have q : f < 1 := by linarith [hf.2]
  have dp : 0 ≤ f-1/2 := sub_nonneg.mpr hf.1
  have a := Gains.tilted ht hu p q
  have b := (Gains.probabilities ht hu).1
  have e : A₀ t - A t f = 2*(f-1/2)*(A₀ t*(1-A t f)) := by
    linarith only [(Gains.tilt_diff ht hu p q).1]
  have g : A₀ t*(1-A t f) ≤ t :=
    (mul_le_of_le_one_right b.le (sub_le_self _ a.1.le)).trans (Gains.base_le ht hu).1
  have h₀ : 0 ≤ A₀ t*(1-A t f) := mul_nonneg b.le (sub_nonneg.mpr a.2.1.le)
  have diff : |A₀ t - A t f| ≤ 2*(f-1/2)*t := by
    rw [e,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left g (by positivity)
  have delta := mul_le_mul h diff (abs_nonneg _) (by positivity)
  rw [←abs_mul] at delta
  change |Gains.step logarithm t*(1-A₀ t)-t| ≤ 5*t^3 at ordinary
  unfold time
  rw [abs_le] at ordinary delta ⊢
  constructor <;> linarith only [ordinary.1,ordinary.2,delta.1,delta.2]

private theorem precise_step (hs : ActualGains.Good s) (i : Mark) (j : Bool) (ρ : ℝ)
    (ht : 0 < t) (hu : 2*t ≤ 1) (fine : Gains.Fine t) (hf : Range f) :
    |quota f ρ s i + avg f s (bonus j i t f) -
      quota f ρ (Gains.next logarithm (TiltGains.law ρ) s t j) i| ≤
      5*t^3 + 4*(f-1/2)*t^2 := by
  have v : 0 ≤ s.v (!j) ∧ s.v (!j) ≤ 1 := by
    cases j <;> simp only [Bool.not_false,Bool.not_true] <;>
      constructor <;> linarith [hs.1,hs.2.1,hs.2.2]
  have ff : 0 ≤ f := by linarith [hf.1]
  rw [delta hs,abs_mul,abs_mul,abs_mul,abs_of_nonneg v.1,abs_of_nonneg ff]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (precise_clock ht hu fine hf)
  split <;> norm_num <;> nlinarith [hf.2,mul_le_mul_of_nonneg_left v.2 ff]

private theorem precise_schedule {a : Jobs} (low : 0 ≤ ρ) (high : ρ ≤ 1) (hf : Range f)
    (mesh : Gains.Mesh (a.map Prod.fst)) :
    ActualGains.Good (plan ρ a) ∧
      ∀ l, (∀ b ∈ l, Good f b) → ∀ i : Mark,
      |mean f i (moves a ++ l) none -
        (quota f ρ (plan ρ a) i + avg f (plan ρ a) (mean f i l))| ≤
        8 + 5*Gains.cubes (a.map Prod.fst) + 4*(f-1/2)*seconds a := by
  induction a with
  | nil =>
    simpa [Gains.cubes,seconds] using schedule low high hf mesh
  | cons a s ih =>
    obtain ⟨t,j⟩ := a
    cases mesh with
    | cons rest ht hu fine _ =>
      obtain ⟨good,ind⟩ := ih rest
      refine ⟨TiltGains.good_next good ht hu j,?_⟩
      intro l ok i
      have yes : ∀ a ∈ [first t,last j t] ++ l, Good f a := by
        rw [List.forall_mem_append]
        exact ⟨fun _ ha => (local_pair j ht hu hf _ ha).1,ok⟩
      have p := ind _ yes i
      simp only [List.cons_append,List.nil_append,identify ρ _ i j ht hu hf] at p
      have e := precise_step good i j ρ ht hu fine hf
      rw [moves,List.append_assoc]
      simp only [List.cons_append,List.nil_append,plan,Gains.evaluate]
      have d : seconds ((t,j)::s) = t^2+seconds s := by simp [seconds]
      have c : Gains.cubes (((t,j)::s).map Prod.fst) = t^3+Gains.cubes (s.map Prod.fst) := by
        simp [Gains.cubes]
      rw [d,c,abs_le]
      constructor <;> linarith only [(abs_le.mp p).1,(abs_le.mp p).2,(abs_le.mp e).1,(abs_le.mp e).2]

theorem Chosen.precise {a : Jobs} (z : Chosen n ρ a) (hn : 2 ≤ n)
    (low : 0 ≤ ρ) (high : ρ ≤ 1) (hf : Range f) (i : Mark) :
    |mean f i (moves a) none - target n ρ f i| ≤ 4000*(1+(f-1/2)*Real.sqrt n) := by
  obtain ⟨_,mesh,_,_,_,cube⟩ := Dyadic.totals logarithm hn
  obtain ⟨v,q⟩ := precise_schedule (a:=a) low high hf (by rw [z.1];exact mesh)
  have w := q [] (by simp) i
  simp only [mean,avg,List.append_nil,sub_self,mul_zero,add_zero,z.1] at w
  have fee := mul_le_mul_of_nonneg_left (z.cost hn) (sub_nonneg.mpr hf.1)
  have nn := mul_nonneg (sub_nonneg.mpr hf.1) (Real.sqrt_nonneg (n:ℝ))
  change Gains.cubes (Dyadic.times ℝ (ActualGains.pairs n)) ≤ 3 at cube
  refine (abs_sub_le _ (quota f ρ (plan ρ a) i) _).trans ?_
  linarith only [w,z.quota_bound low high hf v i,fee,nn,cube,hf.2]

end
end ThinMatmul.Border.Tail
