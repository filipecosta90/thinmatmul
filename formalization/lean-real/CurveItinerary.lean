import CurveFinance
import CurveRuns
import StraightCap

/-! An asymmetric finite schedule with all three issued and returned
dot lengths. The same choice of held axes is used in the three runs. -/
set_option autoImplicit false
namespace ThinMatmul.Aspect.Scale
open MultiState (Leg rootX)
open Population (ell r)
open SingleRun (loan)
open Shape (gain)
open Splits (Plays Stable Aligneds)
open ShortListScale (Φ scale)
noncomputable section
variable {n d C : ℕ}

theorem issued (a : Plays n d) (hc : 150001 ≤ C) (hn : 257 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) :
    (2:ℝ)^(outer C n d - ((C+150000:ℕ):ℝ)*d) ≤
      SingleRun.run n (seed C n d) a.lists := by
  have start : 2^(21008*d*(r n*ell n)*ell n) ≤ seed C n d := by
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    calc
      _ = 21008*(r n*ell n)*ell n*d := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (by omega)))
  have u := (a.initial_copies hn hd hu start).2
  have e : (2:ℝ)^(outer C n d) = seed C n d := by
    rw [seed,Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast]
    unfold outer scale BlockVariance.sigma
    push_cast
    ring_nf
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),e,div_le_iff₀ (by positivity),mul_comm]
  apply le_trans (Nat.cast_le.mpr u)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast
    (Nat.mul_le_mul_right d (by omega : 10264 ≤ C+150000)))

theorem itinerary (hc : 150001 ≤ C) :
    ∃ N : ℕ, 513 ≤ N ∧ ∀ s : Size, Curved s → ∀ n ≥ N, ∀ d, Data C s.x n d →
      (∀ i, 1/(18*√(n:ℝ)) ≤ gain s.a s.b s.c i) →
      Nonempty (Itinerary s C (C+150000) n d) := by
  obtain ⟨N,h⟩ := SingleRun.eventual_loan 1 300000
  refine ⟨max 513 N,le_max_left ..,?_⟩
  intro s curve n hn d data bound
  have tiny : (4*loan 300000 n)^3 ≤ n^2 := by simpa only [one_mul] using h n (by omega)
  have hn' : 257 ≤ n := by omega
  have hd : n*r n*ell n ≤ d := by
    rw [Nat.mul_assoc]
    exact data.many
  have hu := data.cap (by omega) (by exact_mod_cast (by omega : 1 ≤ C))
  have nd : n ≤ d := (Nat.le_mul_of_pos_right _ (Population.mesh_size hn').1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos _)).trans hd)
  have hb := curve.pos.trans_le s.cb
  have ha := hb.trans_le s.ba
  let z := Shape.z s.a s.b s.c
  have law : Gains.Law Splits.axes z := Shape.z_law ha hb curve.pos
  obtain ⟨w,bal⟩ := Splits.choose law (show 2 ≤ n by omega)
  obtain ⟨y,r',size,origin⟩ := Splits.initial w n
  let a : Plays n d := ⟨⟨w⟩,⟨w⟩,⟨w⟩⟩
  have ok (m : ℕ) : Stable z (⟨w⟩ : Splits.Table m n) := ⟨law,bal,bound⟩
  obtain ⟨ts,us,vs,G,al,bl,cl,eq,live,jobs,⟨route⟩⟩ :=
    Splits.route a hn' hd nd (ok _) (ok _) (ok _) (origin _) (origin _) (origin _)
  obtain ⟨ints,moves,_,len⟩ := a.three_counts hn' hd hu
  have funds (i : Leg) :
      0 < Loan.roll n (capital C d) (ts++us++vs) (index i) ∧
      |Real.logb 2 (Loan.roll n (capital C d) (ts++us++vs) (index i):ℝ) -
        2*n*d*gain s.a s.b s.c i| ≤ ((C+150000:ℕ):ℝ)*d := by
    rw [show 2*(n:ℝ)*d*gain s.a s.b s.c i = 2*gain s.a s.b s.c i*n*d by ring]
    push_cast
    exact Splits.funds hn' hu hd hc tiny a (ok _) (ok _) (ok _) al bl cl i
      (Shape.gain_lt_one ha hb curve.pos i).le
  refine ⟨⟨ts++us++vs,fun _ => rootX y r',G,route,?_,?_,live,?_,?_,?_,?_,?_,jobs,?_,?_,?_⟩⟩
  · intro i
    simp [GroupSize.Exact,rootX]
    omega
  · intro i
    simp only [MultiState.Shape.need,rootX]
    omega
  · rw [eq]
    exact fun _ h => a.group_size hn' hd hu h
  · rw [eq]
    exact fun _ h => (a.each hn' hd hu h).1
  · rw [eq]; exact moves
  · rw [eq]; exact ints
  · rw [eq]; exact len
  · rw [eq]; exact issued a hc hn' hd hu
  · intro i
    obtain ⟨pos,b⟩ := funds i
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) (by exact_mod_cast pos)).mp
    linarith only [(abs_le.mp b).1]
  · intro i
    obtain ⟨pos,b⟩ := funds i
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by exact_mod_cast pos)).mp
    linarith only [(abs_le.mp b).2]

end
end ThinMatmul.Aspect.Scale
