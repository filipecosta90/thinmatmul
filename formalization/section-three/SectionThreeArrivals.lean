import SectionThreeVolume
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5500
namespace ThinMatmul.Border.Refresh.Poisson
noncomputable section
open Real Finset MeasureTheory
open scoped Classical
variable {m n k : ℕ} {Z x y : Fin 3 → ℝ} {s t : List (Fin 3)} {i j o : Fin 3}
  {T d h u : ℝ} {ts : List ℝ} {f : (Fin 3 → ℝ) → ℝ}
/-! Integrate over the actual continuous arrival times. Suppressing the
factor exp(-T), a layer integrates exactly m points, while 'upto' permits
any number through m. Cutting at the first arrival yields a renewal identity. -/
open intervalIntegral

def layer (Z : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ) (o : Fin 3)
    (x : Fin 3 → ℝ) (T : ℝ) (m : ℕ) :=
  ∑ s ∈ words m, wordProb Z s * vol f (o::s) x T

def upto (Z : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ) (o : Fin 3)
    (x : Fin 3 → ℝ) (T : ℝ) (m : ℕ) :=
  ∑ j ∈ range (m+1), layer Z f o x T j

theorem layer_pos (hz : Valid Z) (hf : Continuous f) (pos : ∀ x, 0 ≤ f x)
    (o : Fin 3) (x : Fin 3 → ℝ) (ht : 0 ≤ T) (m : ℕ) : 0 ≤ layer Z f o x T m :=
  sum_nonneg fun s _ => mul_nonneg (positive_word hz s) (vol_pos hf pos _ _ ht)

theorem layer_cont (hf : Continuous f) (i j : Fin 3) (x Z : Fin 3 → ℝ) (T : ℝ) (m : ℕ) :
    Continuous fun t => layer Z f j (bump i t x) (T-t) m :=
  continuous_finsetSum _ fun s _ => continuous_const.mul (slice_cont hf (j::s) i x T)

theorem upto_cont (hf : Continuous f) (i j : Fin 3) (x Z : Fin 3 → ℝ) (T : ℝ) (m : ℕ) :
    Continuous fun t => upto Z f j (bump i t x) (T-t) m :=
  continuous_finsetSum _ fun n _ => layer_cont hf i j x Z T n

@[simp] theorem layer_zero : layer Z f o x T 0 = f (bump o T x) := by
  simp [layer,words,wordProb,vol]

@[simp] theorem upto_zero : upto Z f o x T 0 = f (bump o T x) := by
  simp [upto]

theorem layer_succ (hf : Continuous f) (Z : Fin 3 → ℝ) (i : Fin 3) (x : Fin 3 → ℝ)
    (T : ℝ) (m : ℕ) :
    layer Z f i x T (m+1) = ∑ j, Z j *
      ∫ t in (0:ℝ)..T, layer Z f j (bump i t x) (T-t) m := by
  rw [layer,words,sum_image (by
      rintro ⟨i,s⟩ _ ⟨j,t⟩ _ h
      simp at h
      exact Prod.ext h.1 h.2),sum_product]
  refine sum_congr rfl fun j _ => ?_
  unfold layer
  rw [integral_finsetSum (f:=fun s t => wordProb Z s * vol f (j::s) (bump i t x) (T-t))
    (fun s _ => (continuous_const.mul (slice_cont hf (j::s) i x T)).intervalIntegrable _ _),mul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [intervalIntegral.integral_const_mul,vol,wordProb,List.map_cons,List.prod_cons,mul_assoc]

theorem shift_slice (hf : Continuous f) (Z : Fin 3 → ℝ) (i j : Fin 3)
    (x : Fin 3 → ℝ) (d T : ℝ) (m : ℕ) :
    (∫ t in (0:ℝ)..d+T, layer Z f j (bump i t x) (d+T-t) m) =
      (∫ t in (0:ℝ)..T, layer Z f j (bump i t (bump i d x)) (T-t) m) +
      (∫ t in (0:ℝ)..d, layer Z f j (bump i t x) (d+T-t) m) := by
  let g := fun t => layer Z f j (bump i t x) (d+T-t) m
  have c : Continuous g := layer_cont hf ..
  conv_rhs => rw [add_comm]
  rw [← integral_add_adjacent_intervals (c.intervalIntegrable 0 d)
    (c.intervalIntegrable d (d+T))]
  congr 1
  have eq := integral_comp_add_left (a:=0) (b:=T) g d
  rw [add_zero] at eq
  rw [←eq]
  apply integral_congr
  intro t _
  dsimp only [g]
  rw [bump_add,show d+T-(d+t)=T-t by ring]

theorem renewal (hf : Continuous f) (Z : Fin 3 → ℝ) (i : Fin 3) (x : Fin 3 → ℝ)
    (d T : ℝ) (m : ℕ) :
    upto Z f i x (d+T) (m+1) = upto Z f i (bump i d x) T (m+1) +
      ∑ j, Z j * ∫ t in (0:ℝ)..d, upto Z f j (bump i t x) (d+T-t) m := by
  have recu (v : Fin 3 → ℝ) (b : ℝ) :
      upto Z f i v b (m+1) = f (bump i b v) +
        ∑ j, Z j * ∫ t in (0:ℝ)..b, upto Z f j (bump i t v) (b-t) m := by
    rw [upto,sum_range_succ',layer_zero,add_comm]
    congr 1
    simp_rw [layer_succ hf]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum]
    unfold upto
    rw [integral_finsetSum (f:=fun n t => layer Z f j (bump i t v) (b-t) n)
      (fun n _ => (layer_cont hf i j v Z b n).intervalIntegrable _ _)]
  rw [recu,recu,bump_add,add_assoc,←sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [←mul_add]
  unfold upto
  simp_rw [integral_finsetSum (f:=fun n t => layer Z f j (bump i t x) (d+T-t) n)
      (fun n _ => (layer_cont hf i j x Z (d+T) n).intervalIntegrable _ _)]
  rw [integral_finsetSum (f:=fun n t => layer Z f j (bump i t (bump i d x)) (T-t) n)
      (fun n _ => (layer_cont hf i j (bump i d x) Z T n).intervalIntegrable _ _),
    ←sum_add_distrib]
  exact congrArg (Z j * ·) (sum_congr rfl fun n _ => shift_slice hf Z i j x d T n)

end
end ThinMatmul.Border.Refresh.Poisson
