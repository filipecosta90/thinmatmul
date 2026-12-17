import IntegralMerge
import ListGeometry
import ThinMatmul.CoordinateBatch

/-!
# From cleared algebra identities to the integer list

Use the same three linear maps for all products at the chosen order.
After projection there are at most two free coordinate indices per
product. The first map retains its simultaneous evaluation on arrays.
-/
namespace ThinMatmul.BudgetTransfer
open ShortListScale IntegralList GroupedCopies GroupedRect.Combine
open SmoothOrders
noncomputable section
universe u
variable {I x y k n q d t : ℕ} {A : ℝ}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

theorem project {r e : ℕ} {L : Type u} [Lean.Grind.CommRing L]
    {F : ListForm L (Target I x y k) r e}
    (hn : 513 ≤ n) (hq : Φ n ≤ q) (ha : 0 ≤ A)
    (fit : k ≤ y) (D : Copies.Coordinates ℤ L d)
    (size : d ≤ 2^commonBits n) (h : Costs n q A F) :
    Costs n q (A+7380) (F.project D) := by
  obtain ⟨ld,md,vd,hd⟩ := project_overhead hn hq size
  have xp := area_pos (I := I) (x := x) (y := y)
  constructor
  · push_cast
    rw [← sq,add,← mul_assoc]
    exact mul_le_mul h.terms vd (by positivity) (mul_nonneg xp nonneg)
  · push_cast
    rw [add,← mul_assoc (area I x y),mul_right_comm _ (factor 7380 (Φ n))]
    exact mul_le_mul h.extra ld (by positivity) (mul_nonneg (mul_nonneg xp nonneg) saving_pos)
  intro a b room
  obtain ⟨G,first,vector⟩ := h.networks a b room
  obtain ⟨H,s,w,z⟩ := CoordinateBatch.projection D G
  refine ⟨H,?_,project_charge h.terms ?_ ha vector w z hd⟩
  · have hh : (H.first.cost:ℝ) ≤ G.first.cost * (10*(d:ℝ)^2) := by exact_mod_cast s
    rw [add,← mul_assoc _ (factor A (Φ n))]
    exact hh.trans (mul_le_mul first md (by positivity)
      (mul_nonneg (mul_nonneg (by positivity) xp) nonneg))
  · unfold area
    exact_mod_cast Nat.mul_le_mul_left I (Nat.mul_le_mul_left x fit)

/-- One projected network per excluded prime followed by a single
integer linear combination. No network for the combined list is assumed. -/
theorem descend {ι : Type} [Fintype ι] {H : ℕ}
    (hn : 513 ≤ n) (hq : Φ n ≤ q) (ha : 0 ≤ A) (s : Shape n q I x y k A)
    (L : ι → ℕ) (m : choices n → ℕ) (w : choices n → ι → ℕ)
    (orders : ∀ i, Reserved n H L i.val (m i) (w i))
    (size : ∀ i, m i ≤ 2^commonBits n)
    (D : ∀ i, Cleared.{u} (Target I x y k) (m i))
    (budget : ∀ i, letI := (D i).ring
      Costs n q A (D i).list) :
    ∃ f, Budget n q (A+7380+34) f := by
  classical
  let e := fun i => (D i).exponent
  obtain ⟨c,one,_⟩ := combine_orders L m w orders e (Finset.univ.sup e)
    (fun i => Finset.le_sup (f := e) (Finset.mem_univ i))
  let pieces := fun i => (D i).piece (c i)
  apply combine pieces _ hn hq (by linarith) (s.raise (by linarith))
  · intro i
    let _ := (D i).ring
    exact project hn hq ha (le_min_iff.mp s.fits).2 (D i).basis
      ((D i).fits.trans (size i)) (budget i)
  · simpa only [pieces,Cleared.piece,e,mul_comm] using one

end
end ThinMatmul.BudgetTransfer
