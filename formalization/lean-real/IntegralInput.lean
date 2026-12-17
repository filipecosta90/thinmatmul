import IntegralProject
import SingleFactor

/-!
# The symmetric, untilted list from a bounded single factor

The construction input below is independent of q. It only concerns
one three-run trace on d roots per side, with d at most n^5. Both
linear programs on the vector side and the simultaneous first program
are derived from the same three sparse layers, for every array size.
-/
namespace ThinMatmul.BudgetTransfer
open ShortListScale SmoothOrders SingleRun IntegralList GroupedCopies
open GroupedWidth (Program)
noncomputable section
universe u
variable {n q t d I x y k C : ℕ} {β : ℝ}

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def Seeds (a : Three n d 0) (I x y k C : ℕ) : Prop :=
  ∀ (p : choices n) (m : ℕ) (w : needed n a.lists → ℕ),
    Reserved n (2^maxBits n) (lengthAt n a.lists) p.val m w → m ≤ 2^commonBits n →
    (let f := charge (paddedAt w)
     ((transforms n a.lists).map f).sum + 2*d*(f (2^n)+f (2^(n+1))) ≤ 11620*(n*d)) →
    Nonempty (Seed n d I x y k C m)

/-- Compile the integer formula *and* all three networks. The two
projections on a product, all Bézout scalars and all ordinary inputs
have already been charged. Scalar multiplication has unit cost here. -/
theorem from_factors (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d)
    (s : Shape n d I x y k C) (a : Three n d 0) (h : Seeds a I x y k C) :
    ∃ f, Budget n q (allowance (3*C+2)+7380+34) f := by
  classical
  obtain ⟨m,w,ord,size,num,_⟩ := three_run_orders a hn (by simp) (roots p).1 (roots p).2
  have supply := fun i => (Classical.choice (h i (m i) (w i) (ord i) (size i) (num i))).compile hn hc p s
  choose f cost using supply
  have pos : 0 ≤ allowance (3*C+2) :=
    le_trans (by positivity) (allow _).1
  have shape := powered hn p (Nat.cast_nonneg _) s
  have large : 3*(C:ℝ)+2 ≤ allowance (3*C+2) := by
    refine le_trans ?_ (allow _).1
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) C]
  exact descend hn p.many pos (shape.raise large) _ m w ord size f cost

/-- The remaining one-factor construction in E and F. The dimensions
are chosen before the excluded prime. No lists or networks, even
at the one-factor scale, are part of this hypothesis. -/
def SingleFactors : Prop :=
  ∃ (C start : ℕ), ∀ n ≥ start, ∀ hn : 513 ≤ n, ∀ d, Φ n ≤ d → d ≤ n^5 →
    ∃ (I x y k : ℕ) (chooseZ : Dyadic.Pair → Bool),
      Shape n d I x y k C ∧ Seeds (traces hn d chooseZ) I x y k C

theorem integral (supply : SingleFactors) : IntegralBudgets := by
  obtain ⟨C,start,h⟩ := supply
  refine ⟨allowance (3*C+2)+7380+34,max start (max 513 (2*(3*C+2+1))),?_,?_⟩
  · have b := (allow (3*C+2)).1
    linarith [Nat.cast_nonneg (α:=ℝ) (3*C+2)]
  intro n hn q hq
  have ge : 513 ≤ n := by omega
  have p := parameters ge hq
  obtain ⟨I,x,y,k,z,s,a⟩ := h n (by omega) ge _ p.shapes.1 p.shapes.2.1
  exact from_factors ge (by omega) p s _ a

theorem fixed_width (supply : SingleFactors) (h₀ : 0 ≤ β) (hβ : β < 1/2) :
    ∃ (ξ : ℝ) (W R : ℕ), 0 < ξ ∧ ∀ (K : Type u) [Field K] (N : ℕ), 2 ≤ N →
      ∃ p : Program K N ⌊(N:ℝ)^β⌋₊, p.Correct ∧ p.work ≤ W*N^2 ∧
        (p.products:ℝ) ≤ (N:ℝ)^2*(1+R*(N:ℝ)^(-ξ)) :=
  ShortGrouping.fixed_width (integral supply) h₀ hβ

end
end ThinMatmul.BudgetTransfer
