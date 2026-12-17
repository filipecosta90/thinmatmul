import BudgetTransfer
import ThinMatmul.MergeBatch

/-!
# Costs after the Bézout combination

An integer network can branch on the same ordinary entries. Neither
the extra row count nor the term count is charged for those branches.
-/
namespace ThinMatmul.BudgetTransfer
open Real ShortListScale IntegralList GroupedCopies GroupedRect.Combine
open SmoothOrders
noncomputable section
variable {I x y k n q : ℕ} {A : ℝ}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

theorem merge_cost (ps : List (Piece (Target I x y k))) (ok : weight ps = 1)
    (fits : k ≤ min x y) (hn : 513 ≤ n) (hq : Φ n ≤ q) (ha : 0 ≤ A)
    (small : ps.length ≤ (choices n).card)
    (works : ∀ p ∈ ps, Costs n q A p.list) :
    Costs n q (A+34) (merge ps) := by
  have xp := area_pos (I := I) (x := x) (y := y)
  have t : (ps.length:ℝ) ≤ factor 29 (Φ n) :=
    (Nat.cast_le.mpr small).trans (choice_count hn)
  have u := t.trans (grow (by norm_num) hq)
  have hp := (phi_bounds hn).1
  have hpos := hp.trans_le hq
  constructor
  · exact (sum_limit ps Piece.products (fun p h => (works p h).terms)).trans
      (absorb_count u xp)
  · refine (sum_limit ps Piece.extra (fun p h => (works p h).extra)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (absorb_count t xp) saving_pos
  intro a b room
  let X := area I x y
  let Y := (a:ℝ)*b*X
  let V := X * factor A q
  let W := Y * factor A (Φ n)
  have yp : 0 ≤ Y := by unfold Y X area; positivity
  have vp : 0 ≤ V := mul_nonneg xp nonneg
  have wp : 0 ≤ W := mul_nonneg yp nonneg
  let E := X * factor A (Φ n) * savingFactor n q
  have supply : ∀ p ∈ ps, p.products ≤ ⌊V⌋₊ ∧ p.extra ≤ ⌊E⌋₊ ∧
      ∃ G : Batch p.list a b, G.first.cost ≤ ⌊W⌋₊ ∧ G.right.cost ≤ ⌊V⌋₊ ∧
        G.decode.cost ≤ ⌊V⌋₊ := by
    intro p h
    obtain ⟨prod,extra,nets⟩ := works p h
    obtain ⟨G,l,r⟩ := nets a b room
    exact ⟨Nat.le_floor prod,Nat.le_floor extra,G,Nat.le_floor l,
      Nat.le_floor ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans r),
      Nat.le_floor ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans r)⟩
  obtain ⟨_,_,_,G,l,r,o⟩ := MergeBatch.uniform ps ok
    (le_min_iff.mp fits).1 (le_min_iff.mp fits).2 _ _ _ _ _ supply
  refine ⟨G,?_,?_⟩
  · apply absorb_merge ha hp t yp
    have bound : (G.first.cost:ℝ) ≤ ps.length*(⌊W⌋₊:ℝ)+(ps.length+1:ℝ)*Y := by
      unfold Y X area
      exact_mod_cast l
    have floor := mul_le_mul_of_nonneg_left (Nat.floor_le wp) (Nat.cast_nonneg ps.length)
    change (G.first.cost:ℝ) ≤ 2*((ps.length:ℝ)*W)+6*((ps.length:ℝ)+1)*Y
    linarith [mul_nonneg (Nat.cast_nonneg ps.length) wp,
      mul_nonneg (Nat.cast_nonneg ps.length) yp]
  · apply absorb_merge ha hpos u xp
    have rb : (G.right.cost:ℝ) ≤ ps.length*(⌊V⌋₊:ℝ)+(ps.length+1:ℝ)*X := by
      unfold X area
      exact_mod_cast r
    have ob : (G.decode.cost:ℝ) ≤ ps.length*(⌊V⌋₊:ℝ)+ps.length*(4*X) := by
      unfold X area
      exact_mod_cast o
    have floor := mul_le_mul_of_nonneg_left (Nat.floor_le vp) (Nat.cast_nonneg ps.length)
    change (G.right.cost:ℝ)+G.decode.cost ≤ 2*((ps.length:ℝ)*V)+6*((ps.length:ℝ)+1)*X
    have xx : 0 ≤ X := xp
    linarith [mul_nonneg (Nat.cast_nonneg ps.length) xx]

theorem combine (L : choices n → Piece (Target I x y k))
    (weighted : ∑ j, (L j).coefficient * (L j).multiplier = 1)
    (hn : 513 ≤ n) (hq : Φ n ≤ q) (ha : 0 ≤ A) (S : Shape n q I x y k A)
    (works : ∀ p, Costs n q A (L p).list) :
    ∃ f, Budget n q (A+34) f := by
  classical
  let ps := Finset.univ.toList.map L
  have h : weight ps = 1 := by
    rw [weight,ScanCircuit.sumOn,show ps = _ from rfl,List.map_map,Finset.sum_map_toList]
    exact weighted
  have length : ps.length ≤ (choices n).card := by simp [ps]
  refine make_budget (merge ps) (by simpa only [h] using! combined ps) (S.raise (by linarith))
    (merge_cost ps h S.fits hn hq ha length ?_)
  intro p hp
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
  exact works j

end
end ThinMatmul.BudgetTransfer
