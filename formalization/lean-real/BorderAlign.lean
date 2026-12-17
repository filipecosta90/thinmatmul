import BorderTrack
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ThinMatmul.Border.Dyad
variable {r s : ℕ}

theorem marked {x y : Fin 3} (i : Fin 3) (e : x ≠ y) :
    remaining y x = i ↔ mark x y i := by
  revert x y i;decide

theorem observed (_hr : 2 ≤ r) {S : Series (s+1)} (x y : Fin 3) (p : ℝ)
    (old : S.output [] = x) (target : S.target 0 = y) (keep : S.chance [] = 1-p)
    (formula : p = 1/((S.p 0:ℝ)+1)) (room : S.p 0+1 ≤ 2*r) :
    Matches r (S.policy ℚ) x y p := by
  have w := S.width 0 (by omega)
  have rate : 0 < p := by rw [formula];positivity
  have sm : p ≤ 1/2 := by
    rw [formula]
    exact one_div_le_one_div_of_le (by norm_num) (by
      linarith [show (2:ℝ) ≤ S.p 0 by exact_mod_cast w])
  have key : S.leg [] = remaining y x := by simp [Series.leg,old,target]
  refine ⟨rate,sm,?_,?_,?_,?_,?_⟩
  · rw [formula]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast room)
  · simp [Series.policy,old,target,eq_comm]
  · by_cases ex : x=y <;> simp [Series.policy,Series.tree,old,target,keep,eq_comm,ex]
  · intro i ne
    change (S.tree []).held = i ↔ _
    rw [S.leg_eq,key]
    exact marked i ne
  intro b i
  by_cases e : x = y
  · simp [Series.policy,Policy.factor,Policy.multiple,Policy.width,target,old,mark,e]
  have k : S.target 0 ≠ S.output [] := by simp [target,old,Ne.symm e]
  have eq := S.factor_eq [] (by simp) k b i
  simp only [Policy.prefixAt,key,List.length_nil] at eq
  simp only [eq,eq_comm (a:=i) (b:=remaining y x),marked i e]
  split
  · have pos : (0:ℝ) < S.p 0 := by exact_mod_cast (show 0 < S.p 0 by omega)
    have pp : 0 < 1-p := by linarith
    rw [eq_div_iff pp.ne',formula]
    cases b <;> simp <;> field_simp <;> ring
  rfl
end ThinMatmul.Border.Dyad
