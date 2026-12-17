import ShortGrouping
import OrderSupply
import IntegralShortList

/-!
# Bookkeeping for the integer list in Appendix H

All estimates are for the same input dimensions. We enlarge the constant
in the exponent when changing coordinates or merging lists. The negative
term −q/n² is left untouched, even for arbitrarily large q. -/
namespace ThinMatmul.BudgetTransfer
open Real ShortListScale IntegralList GroupedCopies GroupedRect.Combine
open Population (r ell ell_pos ell_lower)
open SmoothOrders
noncomputable section
universe u
variable {I x y k n q d U V : ℕ} {A B C : ℝ}

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def factor (A : ℝ) (t : ℕ) := (2:ℝ)^(A*t)
def savingFactor (n q : ℕ) := (2:ℝ)^(-(q:ℝ)/(n:ℝ)^2)
def area (I x y : ℕ) : ℝ := I*(x*(y:ℝ))

theorem area_pos : 0 ≤ area I x y := by unfold area; positivity
theorem nonneg : 0 ≤ factor A n := by unfold factor; positivity
theorem saving_pos : 0 ≤ savingFactor n q := by unfold savingFactor; positivity
theorem one (h : 0 ≤ A) (n : ℕ) : 1 ≤ factor A n :=
  one_le_rpow (by norm_num) (by positivity)

theorem add (A B : ℝ) (n : ℕ) : factor (A+B) n = factor A n * factor B n := by
  rw [factor,factor,factor,add_mul,Real.rpow_add (by norm_num)]

theorem raise_cost (le : A ≤ B) (n : ℕ) : factor A n ≤ factor B n :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))

theorem grow (ha : 0 ≤ A) (le : n ≤ q) : factor A n ≤ factor A q :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast le) ha)

theorem absorb (a : ℕ) (hn : 0 < n) :
    (2:ℝ)^a ≤ factor (a:ℝ) n := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn))

theorem phi_bounds (hn : 513 ≤ n) :
    0 < Φ n ∧ ell n ≤ Φ n ∧ commonBits n ≤ 2456*Φ n := by
  obtain ⟨h,s,_⟩ := BlockVariance.parameters hn
  have p : 0 < n := by omega
  unfold Φ commonBits
  have e := Nat.le_of_succ_le (ell_pos n)
  have low : ell n ≤ (ell n)^2 := by nlinarith [ell_pos n]
  exact ⟨by positivity,low.trans (s.trans (Nat.le_mul_of_pos_left _ p)),by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ s)⟩

theorem dimensions (hn : 513 ≤ n) (hd : d ≤ 2^commonBits n) :
    (d:ℝ) ≤ factor 2456 (Φ n) := by
  have h := hd.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (phi_bounds hn).2.2)
  have hh : (d:ℝ) ≤ (2:ℝ)^(2456*Φ n) := by exact_mod_cast h
  rw [← Real.rpow_natCast] at hh
  push_cast at hh
  exact hh

theorem choice_count (hn : 513 ≤ n) : ((choices n).card:ℝ) ≤ factor 29 (Φ n) := by
  have cap : (choices n).card ≤ n^26+3 := by
    rw [choices, Nat.primesLE_eq_filter_range]
    have a := Finset.card_filter_le (Finset.range (n^26+2+1)) Nat.Prime
    rw [Finset.card_range] at a
    exact a
  have h : n^26 ≤ 2^(ell n * 26) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (ell_lower _) _
  have t : ell n * 26 + 3 ≤ 29*Φ n := by
    have b := (phi_bounds hn).2.1
    have c := ell_pos n
    omega
  have u := Nat.pow_le_pow_right (by decide : 0 < 2) t
  rw [pow_add] at u
  have le : (choices n).card ≤ 2^(29*Φ n) := by
    have : 0 < 2^(ell n*26) := by positivity
    omega
  have r : ((choices n).card:ℝ) ≤ (2:ℝ)^(29*Φ n) := by exact_mod_cast le
  rw [← Real.rpow_natCast] at r
  push_cast at r
  exact r

/-- The dimension constraints are independent of the excluded prime. -/
structure Shape (n q I x y k : ℕ) (A : ℝ) : Prop where
  copies : 0 < I
  nonempty : 0 < k
  fits : k ≤ min x y
  multiplicity : logb 2 I ≤ A*q*scale n
  rows : logb 2 x ≤ n*(q:ℝ)+A*q
  cols : logb 2 y ≤ n*(q:ℝ)+A*q
  width : n*(q:ℝ)/2-A*q ≤ logb 2 k

theorem Shape.raise (s : Shape n q I x y k A) (le : A ≤ B) : Shape n q I x y k B := by
  have r := mul_le_mul_of_nonneg_right le (Nat.cast_nonneg q)
  have sc : 0 ≤ scale n := by unfold scale; positivity
  exact ⟨s.copies,s.nonempty,s.fits,s.multiplicity.trans (mul_le_mul_of_nonneg_right r sc),
    s.rows.trans (by linarith),s.cols.trans (by linarith),by linarith [s.width]⟩

/-- Network budgets for a single identity. The scalar multiplying
the tensor can be any integer. -/
structure Costs (n q : ℕ) (A : ℝ) {L : Type u} [Lean.Grind.CommRing L]
    {r e : ℕ} (F : ListForm L (Target I x y k) r e) : Prop where
  terms : (r:ℝ) ≤ area I x y * factor A q
  extra : (e:ℝ) ≤ area I x y * factor A (Φ n) * savingFactor n q
  networks : ∀ a b : ℕ, q ≤ a*b → ∃ G : Batch F a b,
    (G.first.cost:ℝ) ≤ (a:ℝ)*b*area I x y*factor A (Φ n) ∧
    (G.right.cost:ℝ)+G.decode.cost ≤ area I x y*factor A q

theorem make_budget {r e : ℕ} (F : ListForm ℤ (Target I x y k) r e)
    (valid : F.multiple id 1) (S : Shape n q I x y k A) (P : Costs n q A F) :
    ∃ f, Budget n q A f := by
  let f : Formula := ⟨I,x,y,k,r,e,F⟩
  have h : (f.m:ℝ) = area I x y := by simp [f,Formula.m,area,mul_assoc]
  refine ⟨f, valid, S.copies, S.nonempty, S.fits, S.multiplicity, S.rows, S.cols,
    S.width,?_,?_,?_⟩
  · rw [h]; exact P.terms
  · rw [h,sub_eq_add_neg,Real.rpow_add (by norm_num),← mul_assoc,← neg_div]
    exact P.extra
  · rw [h]; exact P.networks


/-- Each projected product has two coordinate indices. Evaluating
the output matrix on the projected products may use three. -/
theorem project_overhead (hn : 513 ≤ n) (hq : Φ n ≤ q)
    (hd : d ≤ 2^commonBits n) :
    (d:ℝ) ≤ factor 7380 (Φ n) ∧
    10*(d:ℝ)^2 ≤ factor 7380 (Φ n) ∧
    (d:ℝ)^2 ≤ factor 7380 q ∧
    10*(d:ℝ)^2+60*(d:ℝ)^3 ≤ factor 7380 q := by
  let t := factor 2456 (Φ n)
  have t1 : 1 ≤ t := one (by norm_num) _
  have t2 : 1 ≤ t^2 := one_le_pow₀ t1
  have t0 : 0 ≤ t := by linarith
  have t3 : t^2 ≤ t^3 := pow_le_pow_right₀ t1 (by decide)
  have cap : 70*t^3 ≤ factor 7380 (Φ n) := by
    have a : (70:ℝ) ≤ factor 7 (Φ n) := by
      have h := absorb 7 (phi_bounds hn).1
      norm_num at h
      linarith
    have b : t^3 = factor (2456+(2456+2456)) (Φ n) := by
      rw [add,add]; unfold t; ring
    rw [b]
    apply (mul_le_mul_of_nonneg_right a nonneg).trans
    rw [← add]
    exact raise_cost (by norm_num) _
  have hh : (d:ℝ) ≤ t := dimensions hn hd
  have a := pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2
  have b := pow_le_pow_left₀ (Nat.cast_nonneg _) hh 3
  have up := grow (by norm_num : (0:ℝ) ≤ 7380) hq
  have tc : t ≤ t^3 := by simpa using pow_le_pow_right₀ t1 (show 1 ≤ 3 by decide)
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem project_charge {Z Z' R W S T : ℕ} {X : ℝ}
    (h : (Z:ℝ) ≤ X * factor A q) (h' : (Z':ℝ) ≤ X)
    (ha : 0 ≤ A) (w : (R:ℝ)+W ≤ X * factor A q)
    (hs : S ≤ R*(10*d^2)) (ht : T ≤ (W+Z+Z')*(20*d^3))
    (cap : 10*(d:ℝ)^2+60*(d:ℝ)^3 ≤ factor 7380 q) :
    (S:ℝ)+T ≤ X*factor (A+7380) q := by
  have xp : 0 ≤ X := le_trans (Nat.cast_nonneg _) h'
  have y := nonneg (A := A) (n := q)
  have small := h'.trans (le_mul_of_one_le_right xp (one ha q))
  have rr : (R:ℝ) ≤ X * factor A q := by linarith [show 0 ≤ (W:ℝ) by positivity]
  have zz : (W:ℝ)+Z+Z' ≤ 3*(X*factor A q) := by linarith [show 0 ≤ (R:ℝ) by positivity]
  rw [add,← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left cap (by positivity))
  have a := Nat.cast_le (α := ℝ) |>.mpr hs
  have b := Nat.cast_le (α := ℝ) |>.mpr ht
  push_cast at a b
  linarith only [a,b,mul_le_mul_of_nonneg_right rr (show 0 ≤ (d:ℝ)^2 by positivity),
    mul_le_mul_of_nonneg_right zz (show 0 ≤ (d:ℝ)^3 by positivity)]

theorem sum_limit {α : Type} (ps : List α) (f : α → ℕ) {x : ℝ}
    (h : ∀ p ∈ ps, (f p:ℝ) ≤ x) : ((ps.map f).sum:ℝ) ≤ ps.length * x := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    have f := h a (by simp)
    have step := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

/-- The merge charges each input vector and each output vector once
per summand. The bound also covers the empty list. -/
theorem absorb_merge {s : ℕ} {X Y : ℝ} (hA : 0 ≤ A) (hn : 0 < n)
    (small : (s:ℝ) ≤ factor 29 n) (xp : 0 ≤ X)
    (h : Y ≤ 2*(s*(X*factor A n))+6*((s:ℝ)+1)*X) :
    Y ≤ X*factor (A+34) n := by
  have f := one hA n
  have u := one (by norm_num : (0:ℝ) ≤ 29) n
  have c : (14:ℝ) ≤ factor 5 n := by
    have p := absorb 5 hn
    norm_num at p
    linarith
  rw [show (34:ℝ) = 29+5 by norm_num,add,add]
  have a := mul_le_mul_of_nonneg_right small (mul_nonneg xp (zero_le_one.trans f))
  have b := mul_le_mul_of_nonneg_right
    (show (s:ℝ)+1 ≤ 2*factor 29 n by linarith) xp
  have d := mul_le_mul_of_nonneg_left f (mul_nonneg (zero_le_one.trans u) xp)
  have e := mul_le_mul_of_nonneg_left c (mul_nonneg (mul_nonneg xp (zero_le_one.trans f))
    (zero_le_one.trans u))
  linarith

theorem absorb_count {s : ℕ} {X : ℝ} (small : (s:ℝ) ≤ factor 29 n) (xp : 0 ≤ X) :
    (s:ℝ) * (X*factor A n) ≤ X*factor (A+34) n := by
  rw [add,mul_left_comm _ X, mul_comm (s:ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (small.trans (raise_cost (by norm_num) n)) nonneg) xp


end
end ThinMatmul.BudgetTransfer
