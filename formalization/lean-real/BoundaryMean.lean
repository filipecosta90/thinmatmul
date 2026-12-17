import BoundaryDrift

/-! Compare the expected credits from a fixed starting label to
the predictions of the same balancing algorithm as in the arithmetic proof. -/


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

abbrev plan (ρ : ℝ) (a : Jobs) := Gains.evaluate logarithm (law ρ) a
def seconds (a : Jobs) := (a.map fun j => j.1^2).sum

theorem start (low : 0 ≤ ρ) (high : ρ ≤ 1) (hf : Range f)
    (ok : ∀ a ∈ l, Good f a) (i : Mark) :
    |mean f i l none - avg f (plan ρ []) (mean f i l)| ≤ 8 := by
  have x := abs_le.mp (spread ok i (some false) none)
  have y := abs_le.mp (spread ok i (some true) none)
  have u : 0 ≤ f*ρ := mul_nonneg (by linarith [hf.1]) low
  have v : 0 ≤ f*(1-ρ) := mul_nonneg (by linarith [hf.1]) (by linarith)
  simp only [avg,plan,Gains.evaluate,Gains.initial,law,Bool.false_eq_true,ite_false,ite_true,abs_le]
  constructor <;> linarith only [hf.2,
    mul_le_mul_of_nonneg_left x.1 u,mul_le_mul_of_nonneg_left x.2 u,
    mul_le_mul_of_nonneg_left y.1 v,mul_le_mul_of_nonneg_left y.2 v]

theorem identify (ρ : ℝ) (s : Gains.State Bool ℝ) (i : Mark) (j : Bool)
    (ht : 0 < t) (hu : 2*t ≤ 1) (hf : Range f) (l : List Move) :
    avg f s (mean f i (first t::last j t::l)) = avg f s (bonus j i t f) +
      avg f (Gains.next logarithm (law ρ) s t j) (mean f i l) := by
  rw [← advance]
  simp only [avg,conditional j i _ l ht hu hf,bonus]
  ring

theorem schedule {a : Jobs} (low : 0 ≤ ρ) (high : ρ ≤ 1) (hf : Range f)
    (mesh : Gains.Mesh (a.map Prod.fst)) :
    ActualGains.Good (plan ρ a) ∧
      ∀ l, (∀ b ∈ l, Good f b) → ∀ i : Mark,
      |mean f i (moves a ++ l) none -
        (quota f ρ (plan ρ a) i + avg f (plan ρ a) (mean f i l))| ≤ 8 + 2*seconds a := by
  induction a with
  | nil =>
    refine ⟨by simp [ActualGains.Good,plan,Gains.evaluate,Gains.initial,law,low,high],?_⟩
    intro l ok i
    have q : quota f ρ (plan ρ []) i = 0 := by cases i <;> simp [quota,plan,Gains.evaluate,Gains.initial]
    simpa only [q,moves,List.nil_append,zero_add,seconds,List.map_nil,List.sum_nil,mul_zero,add_zero]
      using start low high hf ok i
  | cons a s ih =>
    obtain ⟨t,j⟩ := a
    cases mesh with
    | cons rest ht hu _ _ =>
      obtain ⟨good,ind⟩ := ih rest
      refine ⟨TiltGains.good_next good ht hu j,?_⟩
      intro l ok i
      have yes : ∀ a ∈ [first t,last j t] ++ l, Good f a := by
        rw [List.forall_mem_append]
        exact ⟨fun _ ha => (local_pair j ht hu hf _ ha).1,ok⟩
      have p := ind _ yes i
      simp only [List.cons_append,List.nil_append,identify ρ _ i j ht hu hf] at p
      have e := error good i j ρ ht hu hf
      rw [moves,List.append_assoc]
      simp only [List.cons_append,List.nil_append,plan,Gains.evaluate]
      have d : seconds ((t,j)::s) = t^2+seconds s := by simp [seconds]
      rw [d,abs_le]
      constructor <;> linarith only [(abs_le.mp p).1,(abs_le.mp p).2,(abs_le.mp e).1,(abs_le.mp e).2]

end
end ThinMatmul.Border.Tail
