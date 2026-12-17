import OriginalScale
import OriginalReader
import BudgetTransfer
import ThinMatmul.GroupedRectSelected

/-!
# Unpadded cache length and first-network budgets

The input size is counted before the temporary slots are added.
A single packet code works for every batch size at least q.
The cost includes the ordinary input wires and both passes in the
network compilation. All logarithmic savings are in base two.
-/
namespace ThinMatmul.WindowPower.Unpadded
open WeightedScan Layer RealScores BudgetTransfer ShortListScale
noncomputable section
universe u
variable {J S : Type} [DecidableEq J] [DecidableEq S]
  {K : Type u} [Lean.Grind.CommRing K] {P D n q t d C B m : ℕ} {γ R : ℝ}

theorem exp_le (C r : ℕ) : Real.exp ((C:ℝ)*r) ≤ factor C r ^ 2 := by
  have half : 1/2 ≤ Real.log 2 := by
    have e := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at e
    linarith
  rw [factor,Real.rpow_def_of_pos (by norm_num),← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right half (show 0 ≤ (C:ℝ)*r by positivity)]

theorem saving_exp (n q : ℕ) :
    Real.exp (-(q:ℝ)/(n:ℝ)^2) ≤ savingFactor n q := by
  have h : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [savingFactor,Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
  simpa only [one_mul] using mul_le_mul_of_nonpos_right h
    (show -(q:ℝ)/(n:ℝ)^2 ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by simp) (sq_nonneg _))

private theorem budget {r : ℕ} (hr : 0 < r) :
    (2:ℝ)^32*(factor C r)^6 ≤ factor (6*C+32) r := by
  have e : factor (6*C) r = (factor C r)^6 := by
    rw [factor,factor,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    push_cast
    congr 1
    ring
  rw [BudgetTransfer.add,e,mul_comm]
  exact mul_le_mul_of_nonneg_left (by simpa using absorb 32 hr) (by positivity)

private theorem padded_overhead {j : ℕ} {f : ℝ} (one : 1 ≤ f)
    (grow : (D:ℝ) ≤ f^2) (fan : (P:ℝ) ≤ f) (depth : (j:ℝ) ≤ f) :
    (overhead P j D:ℝ) ≤ 7*f^4 := by
  unfold overhead
  push_cast
  have pos : 0 ≤ f := by linarith
  calc
    _ ≤ f^4+f^2*(3*(f+f)*f) := by
      have h : 1 ≤ f^4 := one_le_pow₀ one
      gcongr
    _ = _ := by ring

private theorem work {r v j b : ℕ} {f : ℝ} (pos : 0 < γ) (rp : 0 ≤ R) (one : 1 ≤ f)
    (grow : (D:ℝ) ≤ f^2) (fan : (P:ℝ) ≤ f) (depth : (j:ℝ) ≤ f)
    (tests : (v:ℝ) ≤ f) (score : R ≤ f*γ) (fits : b^t ≤ m)
    (bill : (r:ℝ)*γ ≤ ((v*(2*100*16*2305*B*b^t*overhead P j D):ℕ):ℝ)*R) :
    ((B*m+2*r:ℕ):ℝ) ≤ B*(m:ℝ)*((2:ℝ)^32*f^6) := by
  have fp : 0 ≤ f := by linarith
  have h := padded_overhead one grow fan depth
  have bnd : (b:ℝ)^t ≤ m := by exact_mod_cast fits
  have cost : (r:ℝ) ≤ f*(2*100*16*2305*B*(m:ℝ)*(7*f^4))*f := by
    apply le_of_mul_le_mul_right _ pos
    refine bill.trans ?_
    push_cast
    rw [mul_assoc _ f γ]
    gcongr
    norm_num
  push_cast
  have a := mul_le_mul_of_nonneg_left (show 1 ≤ f^6 from one_le_pow₀ one) (show 0 ≤ (B:ℝ)*m by positivity)
  have hp : (0:ℝ) ≤ B*m*f^6 := by positivity
  linarith only [a,hp,cost]


private theorem length_bound {s v : ℕ} (hn : 513 ≤ n)
    (tests : (v:ℝ) ≤ factor C (Φ n)) (fits : s^t ≤ m) :
    (v:ℝ)*2*(s:ℝ)^t*Real.exp ((C:ℝ)*(Φ n:ℝ) - q/(n:ℝ)^2) ≤
      (m:ℝ)*factor (6*C+32) (Φ n)*savingFactor n q := by
  let f := factor C (Φ n)
  have h : 1 ≤ f := BudgetTransfer.one (by positivity) _
  have hf : 0 ≤ f := by linarith
  have hp := (phi_bounds hn).1
  have eq : (s:ℝ)^t ≤ m := by exact_mod_cast fits
  have grow : Real.exp ((C:ℝ)*(Φ n:ℝ)) ≤ f^2 := exp_le C _
  have sv := saving_exp n q
  rw [sub_eq_add_neg,Real.exp_add,← neg_div]
  calc
    _ ≤ f*2*(m:ℝ)*(f^2*savingFactor n q) := by
      have hs := saving_pos (n := n) (q := q)
      gcongr
    _ = (m:ℝ)*(2*f^3)*savingFactor n q := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ saving_pos
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans ?_ (budget hp)
      exact mul_le_mul (by norm_num) (pow_le_pow_right₀ h (by decide : 3 ≤ 6))
        (by positivity) (by positivity)

theorem cache_cost (a : Layout J S) (fs : List (Step K S P)) (bs : List (Band S ℝ))
    (hn : 513 ≤ n) (hc : 2*(C+1) ≤ n) (p : WideList.Parameters n (Φ n) q t d)
    (pos : 0 < γ) (upper : γ ≤ R) (rate : (d:ℝ)/(n:ℝ)^2 ≤ γ)
    (hD : 1 ≤ D) (pad : a.slots.size ≤ a.orig.size*D)
    (growth : (D:ℝ) ≤ Real.exp ((C:ℝ)*(Φ n:ℝ)))
    (cap : Bounded bs n γ R) (moment : Moments bs a.slots γ n exponential)
    (fan : (P:ℝ) ≤ factor C (Φ n)) (depth : (fs.length:ℝ) ≤ factor C (Φ n))
    (tests : (visits bs:ℝ) ≤ factor C (Φ n)) (score : R ≤ factor C (Φ n)*γ)
    (fits : a.orig.size^t ≤ m) :
    ∀ c : Code K γ R t, ∀ B ≥ q,
      ((cacheList bs a.slots t γ n).length:ℝ) ≤ (m:ℝ)*factor (6*C+32) (Φ n)*savingFactor n q ∧
      ((B*m+2*cost a fs bs n c B:ℕ):ℝ) ≤ B*(m:ℝ)*factor (6*C+32) (Φ n) ∧
      ∀ X : Fin B → List J → K, fill a fs bs n c X =
        Table.fill fs bs a.slots a.distinct n c (fun i => padded a t (X i)) := by
  have ge : (D:ℝ) ≤ Real.exp ((C:ℝ)*(n*BlockVariance.sigma n)) := by
    simpa only [Φ,Nat.cast_mul] using growth
  intro c
  have hc := scaled_inputs a fs bs hn hc p pos upper rate hD pad ge cap moment c
  intro B hb
  obtain ⟨bill,same⟩ := hc B hb
  refine ⟨?_,?_,fun X => (same X).2⟩
  · obtain ⟨size,eval⟩ := same (fun _ _ => 0)
    rw [eval,Table.size,cacheSlots_length] at size
    apply size.trans
    simpa only [Φ,Nat.cast_mul] using length_bound (q := q) hn tests fits
  · apply (work pos (pos.le.trans upper) (BudgetTransfer.one (by positivity) _)
      (growth.trans (exp_le _ _)) fan depth tests score fits bill).trans
    exact mul_le_mul_of_nonneg_left (budget (phi_bounds hn).1) (by positivity)


theorem polynomial {j : ℕ} (hn : 513 ≤ n) (h : j ≤ n^C) : (j:ℝ) ≤ factor C (Φ n) := by
  have hφ : n ≤ Φ n :=
    Nat.le_mul_of_pos_right _ (by have := (BlockVariance.parameters hn).1; omega)
  have bound : n ≤ 2^(Φ n) := (Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_right (by decide) hφ)
  have large : j ≤ 2^(C*Φ n) := by
    rw [mul_comm,pow_mul]
    exact h.trans (Nat.pow_le_pow_left bound _)
  rw [factor,← Nat.cast_mul,Real.rpow_natCast]
  exact_mod_cast large

/-- Polynomial degree hypotheses suffice for the step count, visits,
predecessors and cap, even when the number of tensor factors is unbounded. -/
theorem cache_polynomial (a : Layout J S) (fs : List (Step K S P)) (bs : List (Band S ℝ))
    (hn : 513 ≤ n) (hc : 2*(C+1) ≤ n) (p : WideList.Parameters n (Φ n) q t d)
    (pos : 0 < γ) (upper : γ ≤ R) (rate : (d:ℝ)/(n:ℝ)^2 ≤ γ)
    (hD : 1 ≤ D) (pad : a.slots.size ≤ a.orig.size*D)
    (growth : (D:ℝ) ≤ Real.exp ((C:ℝ)*(Φ n:ℝ)))
    (cap : Bounded bs n γ R) (moment : Moments bs a.slots γ n exponential)
    (fan : P ≤ n^C) (depth : fs.length ≤ n^C) (tests : visits bs ≤ n^C)
    (score : R ≤ (n:ℝ)^C*γ) (fits : a.orig.size^t ≤ m) :
    ∃ c : Code K γ R t, ∀ B ≥ q,
      ((cacheList bs a.slots t γ n).length:ℝ) ≤ (m:ℝ)*factor (6*C+32) (Φ n)*savingFactor n q ∧
      ((B*m+2*cost a fs bs n c B:ℕ):ℝ) ≤ B*(m:ℝ)*factor (6*C+32) (Φ n) ∧
      ∀ X : Fin B → List J → K, fill a fs bs n c X =
        Table.fill fs bs a.slots a.distinct n c (fun i => padded a t (X i)) := by
  have le : (n:ℝ)^C ≤ factor C (Φ n) := by
    simpa only [Nat.cast_pow] using polynomial hn (le_refl (n^C))
  obtain ⟨c⟩ := construct (K:=K) pos upper p.positive.2.1
  refine ⟨c,?_⟩
  exact cache_cost a fs bs hn hc p pos upper rate hD pad growth cap moment
    (polynomial hn fan) (polynomial hn depth) (polynomial hn tests)
    (score.trans (mul_le_mul_of_nonneg_right le pos.le)) fits c


private theorem ordinary_charge {x u v : ℕ} (hx : x ≤ u) (hv : v ≤ 2*u) :
    x+2*v ≤ u*5 := by omega

/-- The reader's stronger charge permits every B ≥ t. -/
theorem reader_work {r s : ℕ} (hn : 513 ≤ n) (fits : s^t ≤ m)
    (bill : r ≤ 2*(B*s^t*n^265)) :
    ((B*m+2*r:ℕ):ℝ) ≤ B*(m:ℝ)*factor 268 (Φ n) := by
  have bound : B*m+2*r ≤ B*m*n^268 := by
    have hp := lt_of_lt_of_le (show 0 < 513 by decide) hn
    have low := Nat.pow_pos (n := 265) hp
    have high : 5 ≤ n^3 := by
      exact ((by decide : 5 ≤ 513).trans hn : 5 ≤ n).trans (Nat.le_self_pow (by decide) n)
    have low' := Nat.mul_le_mul_left (B*m) low
    have bill' := bill.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ fits)))
    rw [show 268 = 265+3 by decide,pow_add,← mul_assoc]
    exact le_trans (ordinary_charge (by simpa only [Nat.mul_one] using low') bill')
      (Nat.mul_le_mul_left _ high)
  have charge : (n:ℝ)^268 ≤ factor 268 (Φ n) := by
    simpa using polynomial hn (le_refl (n^268))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left charge
    (show 0 ≤ (B:ℝ)*m by positivity))
  exact_mod_cast bound

theorem reader_length {r s : ℕ} (hn : 513 ≤ n) (fits : s^t ≤ m)
    (bound : (r:ℝ) ≤ (n:ℝ)^17 * (s:ℝ)^t * Real.exp (-(2*(q:ℝ)/(n:ℝ)^2))) :
    (r:ℝ) ≤ (m:ℝ)*factor 268 (Φ n)*savingFactor n q := by
  have low : (s:ℝ)^t ≤ m := by exact_mod_cast fits
  have h : (n:ℝ)^17 ≤ factor 268 (Φ n) := by
    have a : (n:ℝ)^17 ≤ factor 17 (Φ n) := by simpa using polynomial hn (le_refl (n^17))
    exact a.trans (raise_cost (by norm_num) _)
  have small : Real.exp (-(2*(q:ℝ)/(n:ℝ)^2)) ≤ savingFactor n q := by
    apply le_trans _ (saving_exp n q)
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    linarith [show 0 ≤ (q:ℝ)/(n:ℝ)^2 by positivity,
      show 2*(q:ℝ)/(n:ℝ)^2 = 2*(q/(n:ℝ)^2) by ring]
  apply bound.trans
  rw [mul_comm ((n:ℝ)^17)]
  exact mul_le_mul (mul_le_mul low h (by positivity) (by positivity)) small
    (by positivity) (mul_nonneg (by positivity) BudgetTransfer.nonneg)

end
end ThinMatmul.WindowPower.Unpadded

namespace ThinMatmul.ReaderPolicy.DyadicBlock.Budget
open WindowPower Layer BlockVariance BlockVariance.Reader RealScores
open BudgetTransfer ShortListScale
universe u
variable {J S : Type} [DecidableEq J] [DecidableEq S]
  {K : Type u} [Lean.Grind.CommRing K] {n d b k q t m : ℕ} (w : Budget K n d b k)

/-- The reader estimates supply the cap and normalization internally.
The only extra size comparison is for the original input alphabet. -/
theorem cache_budget (hn : 513 ≤ n) (params : WideList.Parameters n (Φ n) q t d)
    (hk : k ≤ n) (a : Unpadded.Layout J S) (fs : List (Step K S (n^5*n^192)))
    (bs : List (Band S ℝ)) (fits : a.orig.size^t ≤ m)
    (pad : a.slots.size ≤ a.orig.size*2)
    (depth : fs.length = (12*d+2)*(parts k w.bands).length+d*slots b w.bands)
    (tests : visits bs = (24*d+12)*(parts k w.bands).length+d*slots b w.bands+1)
    (cap : Bounded bs n (gap ℝ n (2*d))
      ((Stage.scoreFactor w.readers:ℝ)*gap ℝ n (2*d)))
    (mom : Moments bs a.slots (gap ℝ n (2*d)) n exponential) :
    ∃ c : w.Packets ℝ t, ∀ B ≥ t,
      ((cacheList bs a.slots t (gap ℝ n (2*d)) n).length:ℝ) ≤
        (m:ℝ)*factor 268 (Φ n)*savingFactor n q ∧
      ((B*m+2*Unpadded.cost a fs bs n c B:ℕ):ℝ) ≤ B*(m:ℝ)*factor 268 (Φ n) ∧
      ∀ X : Fin B → List J → K, Unpadded.fill a fs bs n c X =
        Table.fill fs bs a.slots a.distinct n c (fun i => Unpadded.padded a t (X i)) := by
  obtain ⟨c,hc⟩ := w.original_budget params hk a fs bs pad depth tests cap mom
  refine ⟨c,fun B hb => ?_⟩
  obtain ⟨bill,same⟩ := hc B hb
  refine ⟨?_,Unpadded.reader_work hn fits bill,fun X => (same X).2⟩
  obtain ⟨size,eq⟩ := same (fun _ _ => 0)
  rw [eq,Table.size,cacheSlots_length] at size
  exact Unpadded.reader_length hn fits size


local instance (h : ℕ) (l : List (Reader K n)) :
    DecidableEq (WindowShear.Cells h (roots l)) := cellEq h l

/-- A single fixed layout of a dyadic block. The packet code works for
the whole cache and the resulting entries evaluate the actual reader. -/
theorem cache_reader (h : ℕ) (hn : 513 ≤ n) (params : WideList.Parameters n (Φ n) q t d)
    (hk : k ≤ n) (hh : n^12 ≤ h) (fits : (w.cellLayout h).orig.size^t ≤ m) :
    let a := w.cellLayout h
    let fs := w.setup.steps w.cuts (fieldBias (A := ℝ)) h w.hn
    let bs := w.setup.intervals w.cuts (fieldBias (A := ℝ)) h w.hn w.hk
    ∃ c : w.Packets ℝ t, ∀ B ≥ t,
      ((cacheList bs a.slots t (gap ℝ n (2*d)) n).length:ℝ) ≤
        (m:ℝ)*factor 268 (Φ n)*savingFactor n q ∧
      ((B*m+2*Unpadded.cost a fs bs n c B:ℕ):ℝ) ≤ B*(m:ℝ)*factor 268 (Φ n) ∧
      ∀ X : Fin B → w.Input h t,
        let data := Unpadded.fill a fs bs n c (w.originalWords h X)
        data = w.fill fieldBias h c X ∧
        ∀ (i : Fin B) (z : w.Address h t) (y : K),
          w.fromTable (fieldBias (A := ℝ)) h X data i z y = w.target h (X i) z*y := by
  let bias := fieldBias (A := ℝ)
  obtain ⟨c,hc⟩ := w.cache_budget hn params hk (w.cellLayout h)
    (w.setup.steps w.cuts bias h w.hn) (w.setup.intervals w.cuts bias h w.hn w.hk)
    fits (w.pad_bound h params.shapes.2.1 hh) (w.depth bias h) (w.boundaries bias h)
    (Stage.score_cap bias h w.hn w.cuts.stages w.hk w.twice_pos)
    (w.moments bias h exponential localBounds)
  refine ⟨c,fun B hb => ?_⟩
  obtain ⟨rows,bill,same⟩ := hc B hb
  refine ⟨rows,bill,fun X => ?_⟩
  have e := same (w.originalWords h X)
  rw [w.original_entrance h X] at e
  refine ⟨e,?_⟩
  rw [e]
  exact w.read_value bias h c X

local instance (h : ℕ) (l : List (Reader K n)) :
    DecidableEq (Carrier h l.length (Space l)) := carrierEq h l

/-- A whole block with changing residue partitions pays once for its
original carrier. No window-specific size or moment hypotheses remain. -/
theorem cache_windows (h : ℕ) (D : w.Block ℝ) (hn : 513 ≤ n)
    (params : WideList.Parameters n (Φ n) q t d) (hk : k ≤ n) (hh : n^12 ≤ h)
    (fits : (w.carrierLayout h).orig.size^t ≤ m) :
    let a := w.carrierLayout h
    let fs := (D.tape h).steps
    let bs := D.tests h
    ∃ c : w.Packets ℝ t, ∀ B ≥ t,
      ((cacheList bs a.slots t (gap ℝ n (2*d)) n).length:ℝ) ≤
        (m:ℝ)*factor 268 (Φ n)*savingFactor n q ∧
      ((B*m+2*Unpadded.cost a fs bs n c B:ℕ):ℝ) ≤ B*(m:ℝ)*factor 268 (Φ n) ∧
      ∀ X : Fin B → Block.Index w h t → K,
        let data := Unpadded.fill a fs bs n c (fun i => byWord t (X i))
        data = D.fill h c X ∧
        ∀ (i : Fin B) (z : Block.Index w (h+1) t) (y : K),
          D.read h X data i z y = D.target h t (X i) z*y := by
  have pad : (w.carrierLayout h).slots.size ≤ (w.carrierLayout h).orig.size * 2 := by
    change (carrier (h+1) w.readers).size ≤ (carrier h w.readers).size * 2
    rw [carrier_size,carrier_size]
    exact w.pad_bound h params.shapes.2.1 hh
  obtain ⟨moment,cap⟩ := D.estimates h exponential localBounds
  obtain ⟨c,hc⟩ := w.cache_budget hn params hk (w.carrierLayout h)
    (D.tape h).steps (D.tests h) fits pad (D.length h) (D.visits h) cap moment
  refine ⟨c,fun B hb => ?_⟩
  obtain ⟨rows,bill,same⟩ := hc B hb
  refine ⟨rows,bill,fun X => ?_⟩
  have e := same (fun i => byWord t (X i))
  rw [w.original_inject h X] at e
  refine ⟨e,?_⟩
  rw [e]
  exact D.exact h c X

end ThinMatmul.ReaderPolicy.DyadicBlock.Budget
