import RefreshLaw
/-! The chronological list of exchange probabilities for the
r-step subdivision of each dyadic interval. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace ThinMatmul.Border.Dyad
open Real
variable {r n : ℕ}

def rate (r k : ℕ) : ℝ := 1/((2*r-k:ℕ):ℝ)
def unit (r : ℕ) := (List.range r).map (rate r)
def rates (r n : ℕ) := (List.replicate n (unit r)).flatten

theorem length (r n : ℕ) : (rates r n).length = n*r := by
  simp [rates,List.length_flatten,unit]

theorem append (r n m : ℕ) : rates r (n+m) = rates r n ++ rates r m := by
  simp only [rates,List.replicate_add,List.flatten_append]

theorem step (r n : ℕ) : rates r (n+1) = unit r ++ rates r n := by
  simp [rates,List.replicate_succ]

theorem select (r n : ℕ) {t : ℝ} (h : t ∈ rates r n) : ∃ k < r, rate r k = t := by
  obtain ⟨x,hx,ht⟩ := List.mem_flatten.mp h
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
  simpa [unit] using ht

theorem bounds {t : ℝ} (h : t ∈ rates r n) :
    1/(2*(r:ℝ)) ≤ t ∧ t ≤ 1/(r:ℝ) := by
  obtain ⟨k,hk,rfl⟩ := select r n h
  have p : 0 < r := by omega
  have q : 0 < (2*r-k) := by omega
  unfold rate
  exact ⟨one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.sub_le _ _),
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show r ≤ 2*r-k by omega))⟩

theorem partial_time (hr : 0 < r) {k : ℕ} (hk : k ≤ r) :
    (((List.range k).map (rate r)).map (fun t => -log (1-t))).sum =
      log ((2*r:ℕ):ℝ) - log ((2*r-k:ℕ):ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.map_append,List.sum_append,ih (by omega)]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    have p : 0 < 2*r-k := by omega
    have q : 0 < 2*r-(k+1) := by omega
    have e : 1-rate r k = ((2*r-(k+1):ℕ):ℝ)/((2*r-k:ℕ):ℝ) := by
      rw [rate,eq_div_iff (by positivity),sub_mul,one_mul,div_mul_cancel₀ _ (by positivity)]
      exact sub_eq_of_eq_add (by exact_mod_cast (show 2*r-k=2*r-(k+1)+1 by omega))
    rw [e,log_div (by positivity) (by positivity)]
    ring

theorem time (hr : 0 < r) (n : ℕ) :
    ((rates r n).map (fun t => -log (1-t))).sum = n*log 2 := by
  induction n with
  | zero => simp [rates]
  | succ n ih =>
    rw [step,List.map_append,List.sum_append,ih,unit,partial_time hr le_rfl,
      show 2*r-r=r by omega,Nat.cast_mul,log_mul (by norm_num) (by positivity)]
    push_cast
    ring

end ThinMatmul.Border.Dyad
