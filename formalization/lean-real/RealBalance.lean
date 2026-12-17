import BoundaryBalanced

/-! A real step has an equal subdivision into pieces at most its square,
so the abstract balancing proof applies to any admissible list of steps. -/
set_option autoImplicit false
namespace ThinMatmul.Gains
open RealScores (logarithm)
noncomputable section
variable {I : Type} [DecidableEq I] {axes : List I} {z : I → ℝ}
variable {t : ℝ} {l : List ℝ}

theorem fine_real (p : 0 < t) : Fine t := by
  let n := ⌈1/t⌉₊
  have np : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  have b : 1 ≤ (n:ℝ)*t := (div_le_iff₀ p).mp (Nat.le_ceil _)
  refine ⟨List.replicate n (t/n),?_,?_⟩
  · rw [List.sum_replicate,nsmul_eq_mul,mul_div_cancel₀ _ nr.ne']
  intro h hm
  have e := (List.mem_replicate.mp hm).2
  subst h
  refine ⟨by positivity,(div_le_iff₀ nr).mpr ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left b p.le]

theorem mesh_real (bound : ∀ t ∈ l, 0 < t ∧ t ≤ 1/2)
    (order : l.Pairwise (fun t s => s ≤ 2*t)) : Mesh l := by
  induction l with
  | nil => exact .nil
  | cons t l ih =>
    obtain ⟨p,u⟩ := bound _ List.mem_cons_self
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp order
    exact .cons (ih (fun s h => bound s (List.mem_cons_of_mem _ h)) rest)
      p (by linarith) (fine_real p) before

theorem balancing_real (law : Law axes z) (bound : ∀ t ∈ l, 0 < t ∧ t ≤ 1/2)
    (order : l.Pairwise (fun t s => s ≤ 2*t)) :
    ∃ s : List (ℝ × I), s.map Prod.fst = l ∧
      (∀ j, Within (2+4*cubes l) ((evaluate logarithm z s).g j - z j*duration logarithm l)) ∧
      (∀ j k, j ≠ k → Within (10+1032*cubes l)
        ((evaluate logarithm z s).b j k - 2*z j*z k*duration logarithm l)) :=
  balancing logarithm law (mesh_real bound order)

end
end ThinMatmul.Gains

