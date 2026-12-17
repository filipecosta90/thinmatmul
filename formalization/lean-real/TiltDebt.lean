import TiltBatch
import TiltBillSum

/-! Exact pooled-column debt. Only the binomial count and rounding
errors are charged per batch. The loss from changing the probabilities is
retained separately, with its full leading constant. -/

set_option autoImplicit false

namespace ThinMatmul.ZeroTilt
open PackedHistory (Batch)
open SingleRun (Trace)
open ThinMatmul.Dyadic (Pair frac level)
open RealScores (logarithm)
open Real (log)
open Population (ell)
noncomputable section
variable {s n M : ℕ}

private theorem tilt_cap (hn : 257 ≤ n) (hs : s ≤ 2*n^5) :
    log ((s:ℝ)+1) + 4*log 2 ≤ 7*ell n*log 2 := by
  have h : s+1 ≤ 2^(5*ell n+2) := calc
    s+1 ≤ n^5*4 := by have := Nat.pow_pos (n:=5) (show 0 < n by omega); omega
    _ ≤ (2^ell n)^5 * 2^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Population.ell_lower n) _)
    _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_add,Nat.mul_comm _ 5]
  have e := Real.log_le_log (by positivity : (0:ℝ) < s+1)
    (show (s:ℝ)+1 ≤ 2^(5*ell n+2) by exact_mod_cast h)
  rw [Real.log_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at e
  have l : 8 ≤ (ell n:ℝ) := by exact_mod_cast SingleRun.room_ell hn
  linarith [mul_le_mul_of_nonneg_right l (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
    Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

private theorem local_cost (T : Trace s n M) (j : Fin 3) (q : Pair) (hq : q.Valid)
    (i : Bool) (hn : 257 ≤ n) (hm : M^2 ≤ n) (hs : s ≤ 2*n^5) :
    let D := (heldCount j i (T.plan q i):ℝ)*Gains.step logarithm (frac ℝ q) - actual T j q i
    0 ≤ D ∧ D ≤ 7*ell n*log 2*(T.plan q i).length +
      (SharpGains.reads (forAxis T j q i):ℝ) * cost n M q i := by
  have small (b : Batch) (hb : b ∈ T.plan q i) :
      let d := (retained b i:ℝ)*Gains.step logarithm (frac ℝ q) - log (factor b (spend q i))
      0 ≤ d ∧ d ≤ 7*ell n*log 2 + (b.s:ℝ)*cost n M q i := by
    obtain ⟨lo,hi⟩ := tilt_batch T hn hm hq i b hb
    have bound := tilt_cap hn ((SingleRun.active_bound (T.data.policy q i) b hb).trans hs)
    exact ⟨lo,by linarith⟩
  unfold actual selected heldCount forAxis
  generalize T.plan q i = bs at *
  induction bs with
  | nil => simp [SharpGains.reads,tagAxis]
  | cons b bs ih =>
    obtain ⟨ll,lu⟩ := small b List.mem_cons_self
    obtain ⟨lo,hi⟩ := ih (fun x hx => small x (List.mem_cons_of_mem _ hx))
    have pos := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    have nn : 0 ≤ 7*ell n*log 2 := by positivity
    by_cases e : b.held = j
    · simp only [List.filter_cons,decide_eq_true_eq,e,ite_true,List.map_cons,List.sum_cons,
        List.length_cons,Nat.cast_add,Nat.cast_one,read_cons]
      constructor <;> linarith
    · simp only [List.filter_cons,decide_eq_true_eq,e,ite_false,List.map_cons,List.sum_cons,
        List.length_cons,Nat.cast_add,Nat.cast_one,zero_add,read_cons]
      constructor <;> linarith

theorem tilt_debt_bound (T : Trace s n M) (j : Fin 3) (bands : List ℕ) (hn : 257 ≤ n)
    (hm : M^2 ≤ n) (hs : s ≤ 2*n^5) :
    0 ≤ debt T j bands ∧ debt T j bands ≤ 7*ell n*log 2*(T.group bands).length +
      tiltBill T j bands := by
  have h : ∀ q ∈ pairs n bands, q.Valid := fun _ h => valid h
  rw [group_eq,debt,paid,tiltBill,SharpGains.total]
  generalize pairs n bands = ps at *
  induction ps with
  | nil => simp
  | cons q ps ih =>
    obtain ⟨l,u⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨l₁,u₁⟩ := local_cost T j q (h q List.mem_cons_self) false hn hm hs
    obtain ⟨l₂,u₂⟩ := local_cost T j q (h q List.mem_cons_self) true hn hm hs
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,Nat.cast_add]
    have e : (T.pair q).length = (T.plan q false).length + (T.plan q true).length :=
      List.length_append
    rw [e,Nat.cast_add,SharpGains.charge]
    simp only [Nat.cast_add] at l u
    simp only [cost,TiltGains.tilt,Bool.false_eq_true,↓reduceIte] at u₁ u₂
    constructor <;> linarith

end
end ThinMatmul.ZeroTilt
