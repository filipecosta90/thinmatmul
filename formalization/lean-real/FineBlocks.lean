import Toss
import OcStart
import LateBand
/-! Dyadic intervals give unit blocks in bits with probability
one half of no reset. The fine mesh also bounds the squared steps. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
namespace ThinMatmul.Border.Tail.Toss
open Real ThinMatmul.Dyadic
open RealScores (logarithm)
noncomputable section

def Regular (l : List ℝ) := ∀ t ∈ l, 0<t ∧ 2*t≤1

theorem duration_facts (l : List ℝ) (hl : Regular l) :
    (l.map Occupancy.duration).sum = ThinMatmul.Gains.duration logarithm l / log 2 ∧
    (l.map (1-·)).prod = exp (-ThinMatmul.Gains.duration logarithm l) := by
  induction l with
  | nil => simp [ThinMatmul.Gains.duration]
  | cons t l ih =>
    have u : 0 < 1-t := by linarith [(hl _ List.mem_cons_self).2]
    obtain ⟨e,f⟩ := ih (fun s h => hl s (List.mem_cons_of_mem _ h))
    simp only [ThinMatmul.Gains.duration,List.map_cons,List.sum_cons,List.prod_cons] at *
    rw [e,f,add_div,neg_add,exp_add]
    refine ⟨rfl,?_⟩
    change _ = exp (- -log (1-t)) * _
    rw [neg_neg,Real.exp_log u]

theorem partition (u n : ℕ) :
    ∃ blocks : List (List ℝ), blocks.length=n ∧
      blocks.flatten=(times ℝ (Dyadic.schedule u n)).reverse ∧ ∀ l∈blocks,
      Regular l ∧ (l.map Occupancy.duration).sum=1 ∧ (l.map (1-·)).prod=1/2 := by
  induction n with
  | zero => exact ⟨[],rfl,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨l,s,e,ok⟩ := ih
    let p := band (visits n u) (stride n u) (visits n u)
    let t := (times ℝ p).reverse
    have v : Regular t := by
      intro x hx
      rw [show t=(p.map (frac ℝ)).reverse from rfl,List.mem_reverse] at hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      have h := (band_path (visits_pos n u) (stride_pos n u) (visits n u)).valid j hj
      exact ⟨(frac_spec h).1,(frac_spec h).2.1⟩
    refine ⟨t::l,by simp [s],?_,?_⟩
    · simp only [List.flatten_cons,e,Dyadic.schedule,times,List.map_append,List.reverse_append]
      rfl
    have sum : ThinMatmul.Gains.duration logarithm t = log 2 := by
      have g := exact_duration logarithm u (n+1)
      have f := exact_duration logarithm u n
      simp only [ThinMatmul.Gains.duration,Dyadic.schedule,times,List.map_append,List.sum_append,
        Nat.cast_succ] at g f
      simp only [ThinMatmul.Gains.duration,t,times,p,List.map_reverse,List.sum_reverse]
      change _ = logarithm.ln 2
      linarith only [g,f]
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · obtain ⟨a,b⟩ := duration_facts _ v
      rw [sum,div_self (log_pos (by norm_num : (1:ℝ)<2)).ne'] at a
      rw [sum,exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2),← one_div] at b
      exact ⟨v,a,b⟩
    exact ok y hy

theorem mesh_size (n : ℕ) (hn : 2 ≤ n) :
    n ≤ 2^((n-1).log2+1) ∧ 2^((n-1).log2+1) ≤ 2*n := by
  have h := Nat.lt_log2_self (n:=n-1)
  have v := Nat.log2_self_le (show n-1 ≠ 0 by omega)
  rw [Nat.pow_succ] at h ⊢
  omega

theorem blocks (n : ℕ) (hn : 2 ≤ n) :
    let s := (times ℝ (wide n)).reverse
    (∃ blocks:List (List ℝ), blocks.length=n ∧ blocks.flatten=s ∧ ∀ l∈blocks,
      (∀ t∈l, 0<t ∧ 2*t≤1) ∧ (l.map Occupancy.duration).sum=1 ∧ (l.map (1-·)).prod=1/2) ∧
    (s.map (fun t=> t^2)).sum ≤ 10 := by
  refine ⟨partition _ _,?_⟩
  let u := (n-1).log2+1
  have b := schedule_bound (K:=ℝ) false u n
  have c : (n:ℝ) * cap ℝ false (2^u) ≤ 1 := by
    change (n:ℝ) * (1/((2^u:ℕ):ℝ)) ≤ _
    rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact Nat.cast_le.mpr (mesh_size n hn).1
  have a : moment ℝ false (Dyadic.schedule u n) ≤ 10 := by
    linarith only [b,c,show (0:ℝ) ≤ 2/(visits n u:ℝ) by positivity]
  simpa [times,moment,weight,Function.comp_def,pow_two,wide,u] using a

end
end ThinMatmul.Border.Tail.Toss

