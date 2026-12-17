import BoundaryTail
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The upper tail of the number of yes bits in a paired schedule.
The two probabilities together cost at most three halves times the
original width, with no assumption on the order of the jobs. -/
set_option autoImplicit false
set_option maxHeartbeats 970000
noncomputable section
namespace ThinMatmul.Border.Tail
open Real
variable {l : List Move} {jobs : Jobs} {f : ℝ} {J : ℕ}

theorem doubled (ok : ∀ a ∈ l, Good f a) :
    run f l (fun w => (2:ℝ)^(w.count true)) ≤ exp (mass f l) := by
  induction l with
  | nil => simp [run,mass]
  | cons a l ih =>
    obtain ⟨p,q,_⟩ := ok a List.mem_cons_self
    have b := ih (fun _ h => ok _ (List.mem_cons_of_mem _ h))
    have e : mass f (a::l)=a.chance f+mass f l := rfl
    rw [run,e,exp_add]
    simp only [List.count_cons_of_ne (by decide : false≠true),List.count_cons_self]
    have z : run f l (fun w => (2:ℝ)^(w.count true+1)) =
        2*run f l (fun w => (2:ℝ)^(w.count true)) := by
      rw [← scale]
      simp [pow_succ']
    rw [z]
    refine le_trans (b:= (a.chance f+1)*run f l (fun w => (2:ℝ)^(w.count true)))
      (le_of_eq (by ring)) ?_
    exact (mul_le_mul_of_nonneg_left b (by positivity)).trans
      (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le)

theorem paired_mass (good : ∀ t ∈ jobs, 0 < t.1 ∧ 2*t.1 ≤ 1) :
    (∀ a ∈ moves jobs, Good (1/2) a) ∧
    mass (1/2) (moves jobs) ≤ (3/2)*(jobs.map Prod.fst).sum := by
  induction jobs with
  | nil => simp [moves,mass]
  | cons a l ih =>
    obtain ⟨t,j⟩ := a
    obtain ⟨p,q⟩ := good _ List.mem_cons_self
    obtain ⟨ok,b⟩ := ih (fun _ h => good _ (List.mem_cons_of_mem _ h))
    have valid : Range (1/2) := by constructor <;> norm_num
    have a := (rates p q valid).1.2
    have e : Gains.B t (1/2)=t/2 := (reference t).2
    rw [moves]
    constructor
    · rw [List.forall_mem_append]
      exact ⟨ok,fun _ h => (local_pair j p q valid _ h).1⟩
    rw [show mass (1/2) (moves l ++ [first t,last j t]) =
      mass (1/2) (moves l)+(Gains.A t (1/2)+Gains.B t (1/2)) by simp [mass,first,last]]
    simp only [List.map_cons,List.sum_cons]
    change Gains.A t (1/2)≤t at a
    linarith

theorem rare (good : ∀ t ∈ jobs, 0 < t.1 ∧ 2*t.1 ≤ 1)
    (cost : (jobs.map Prod.fst).sum ≤ J) :
    1 - (2:ℝ)^(-(J:ℝ)) ≤
      run (1/2) (moves jobs) (fun w => if w.count true ≤ 4*J then 1 else 0) := by
  obtain ⟨ok,b⟩ := paired_mass good
  have low : 1/2 ≤ log 2 := by
    have p := log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ)⁻¹)
    rw [log_inv] at p
    linarith
  have a : exp (mass (1/2) (moves jobs)) ≤ (2:ℝ)^(3*J) := by
    rw [← rpow_natCast,rpow_def_of_pos (by norm_num : (0:ℝ)<2),exp_le_exp]
    push_cast
    linarith only [b,cost,mul_le_mul_of_nonneg_right low (Nat.cast_nonneg (α:=ℝ) J)]
  have m := (doubled ok).trans a
  let cut := (2:ℝ)^(4*J)
  have cp : 0<cut := by unfold cut;positivity
  have g : run (1/2) (moves jobs) (fun _ => cut) ≤
      run (1/2) (moves jobs) (fun w =>
        cut*(if w.count true ≤ 4*J then 1 else 0)+(2:ℝ)^w.count true) := by
    apply mono ok
    intro w
    split
    · rw [mul_one]
      exact le_add_of_nonneg_right (by positivity)
    · next large =>
      rw [mul_zero,zero_add]
      exact pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (le_of_not_ge large)
  rw [constant,plus,scale] at g
  have eq : cut*(2:ℝ)^(-(J:ℝ))=(2:ℝ)^(3*J) := by
    rw [rpow_neg (by norm_num : (0:ℝ)≤2),rpow_natCast,← div_eq_mul_inv,div_eq_iff (by positivity),
      ← pow_add,show 3*J+J=4*J by omega]
  apply le_of_mul_le_mul_left _ cp
  rw [mul_sub,mul_one,eq]
  linarith only [g,m]

end ThinMatmul.Border.Tail
