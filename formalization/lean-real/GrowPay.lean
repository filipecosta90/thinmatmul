import GrowYield
/-! Transfer the value of a root to the area of the resulting strips.
The continuation value may depend on the duration of this root. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
noncomputable section
namespace ThinMatmul.Border.Grow
open Paired
universe u
open Fine (lg pow size prod pos mono)
open Real
open scoped Classical
variable {K : Type u} [Field K] {ι : Type} {F H B I t n r q d J m p k : ℕ}
    {τ ε α ρ D R : ℝ} {V W : Box}
    {L U : Gains} {a : Tail.Jobs} {g : Chunks}
variable {δ x y b E G Z ν c A : ℝ} {M P : ℕ}
variable {ℓ j s i w : ℕ} {C : ℝ}

open Tail.Toss.Root (Pass occupation)

theorem discount (Y : Law ι) (u : ι → ℝ) (a : ℝ) :
    Y.test (fun i => u i-a) = Y.test u - a*Y.total := by
  unfold Law.test Law.total
  rw [←totalWeight.factor]
  generalize Y.U.keys = l
  induction l with
  | nil => simp [totalWeight]
  | cons i l ih =>
    simp only [totalWeight,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem pay {v : ℝ → ℝ} {σ l a₀ : ℝ}
    (s : Setup n F H B r I q τ ε L U a g)
    (time : g.length ≤ q) (sz : Sizes V L U) (fit : 2^n*I ≤ J)
    (cost : (1-2*ν)*(J:ℝ) ≤ (I:ℝ)*2^n*((1-Grid.loss F)^11)^g.length)
    (err : (g.length:ℝ)*ε ≤ ν) (vn : 0 ≤ ν) (vs : 2*ν ≤ 1)
    (ok : ∀ t, 0 ≤ v t ∧ v t ≤ 1)
    (likely : α-ν ≤ Tail.run (1/2) (Tail.moves a) (fun b =>
       v (occupation a b)*Tail.hit (Pass n σ c C l a) b))
    (high : α ≤ 1) (ap : 0 ≤ a₀)
    (later : ∀ (W : Box) (m : ℕ), (I:ℝ)*survival F τ^g.length ≤ m →
      ∀ b : List Bool, b.length = (Tail.moves a).length → Pass n σ c C l a b →
      Close F g.length V W (scores a b) →
      Earn K W m P k (v (occupation a b)-a₀)) :
    Earn K V J P k (α-(a₀+4*ν)) := by
  obtain ⟨ι,Y,T,y,base,legal,one,price,near⟩ := launch K s time sz fit
  obtain ⟨u,avg,_,hist⟩ := reward s.jobs_good ok near likely
  let A := area V J
  have nn : 0 ≤ A := by unfold A area;positivity
  have mn := sub_nonneg.mpr vs
  have low (i : ι) (hi : i ∈ Y.U.keys) :
      A*(1-2*ν)*Y.mass i ≤ area (Y.U.dots i) (Y.U.count i) := by
    have e := legal.lower i hi
    rw [Stack.price,price i hi] at e
    have delta := mul_le_mul_of_nonneg_right cost
      (show 0 ≤ (V 1:ℝ)*V 2*Y.mass i from mul_nonneg (by positivity) (legal.positive i hi))
    unfold A area
    linarith only [e,delta]
  refine combine_rows (R:=fun i => u i-a₀) base one low (mul_nonneg nn mn) legal.positive ?_ ?_
  · rw [discount,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ nn
    have bound : α - 2*ν - a₀ ≤ Y.test u - a₀*Y.total := by
      linarith only [err,avg,mul_le_of_le_one_right ap legal.cap]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left bound mn)
    linarith only [mul_le_of_le_one_right vn high, sq_nonneg ν,mul_nonneg vn ap]
  intro i hi
  rcases hist i with z|⟨b,len,pass,close,val⟩
  · exact free (by linarith)
  rw [←val]
  exact later _ _ (legal.inventory i hi) b len pass close

end ThinMatmul.Border.Grow
