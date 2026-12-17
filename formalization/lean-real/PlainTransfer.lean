import PlainInput
import PlainCost
import IntegralInput

/-!
# The symmetric list with addition and subtraction gates

The single-factor input is the same as for the arithmetic list, with a
bound on the size of each cleared edge and on the clearing exponent.
All the larger coefficients used by the compiler are accounted for.
-/
namespace ThinMatmul.BudgetTransfer
open ShortListScale SmoothOrders SingleRun IntegralList GroupedCopies
open GroupedRect.Combine IntegerGates
noncomputable section
universe u
variable {n q t d I x y k C : ℕ} {A η : ℝ}

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def SmallSeeds {μ : ℕ} (a : Three n d μ) (I x y k C : ℕ) (W : ℕ := C*n)
    (padLimit : ℝ := Real.exp ((C:ℝ)*Φ n)) : Prop :=
  ∀ (p : choices n) (m : ℕ) (w : needed n a.lists → ℕ),
    Reserved n (2^maxBits n) (lengthAt n a.lists) p.val m w → m ≤ 2^commonBits n →
    (let f := charge (paddedAt w)
     ((transforms n a.lists).map f).sum + 2*d*(f (2^n)+f (2^(n+1))) ≤ 11620*(n*d)) →
    ∃ a : Seed n d I x y k C m W padLimit, a.Small

def finalCost (C : ℕ) := 2*overhead C+20000

theorem final_large (C : ℕ) : 3*(C:ℝ)+2 ≤ finalCost C := by
  have h := (allow (3*C+2)).1
  push_cast at h
  unfold finalCost overhead
  linarith [Nat.cast_nonneg (α:=ℝ) C]

/-- Same formula, same choice of n and same three networks.
Every scale gate has been replaced by additions and subtractions. -/
theorem compile_plain (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d)
    (s : Fits I x y k) (a : Three n d 0) (h : SmallSeeds a I x y k C) :
    ∃ (r e : ℕ) (F : ListForm ℤ (Target (I^t) (x^t) (y^t) (k^t)) r e),
      F.multiple id 1 ∧ PlainCosts n q (finalCost C) F := by
  have fit : k^t ≤ min (x^t) (y^t) := le_min
    (Nat.pow_le_pow_left (le_min_iff.mp s.fits).1 _) (Nat.pow_le_pow_left (le_min_iff.mp s.fits).2 _)
  obtain ⟨ps,b⟩ := IntegralPlain.three_run
    (B:=limits n q (I^t) (x^t) (y^t) (overhead C))
    (I:=I^t) (x:=x^t) (y:=y^t) (z:=k^t) a hn (by simp) (roots p).1 (roots p).2
    (by
      intro j m w ord size num
      obtain ⟨u,small⟩ := h j m w ord size num
      exact u.source hn hc p s size small)
  have pos : 0 ≤ overhead C := by
    have h := (allow (3*C+2)).1
    unfold overhead
    linarith [Nat.cast_nonneg (α:=ℝ) (3*C+2)]
  exact ⟨_,_,merge ps,b.exact_list,plain_cost hn p.many pos fit b⟩

theorem plain_list (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d)
    (s : Shape n d I x y k C) (a : Three n d 0) (h : SmallSeeds a I x y k C) :
    ∃ F : Formula, F.Valid ∧ Shape n q F.I F.x F.y F.k (finalCost C) ∧
      PlainCosts n q (finalCost C) F.list := by
  obtain ⟨r,e,F,ok,b⟩ := compile_plain hn hc p s.toFits a h
  exact ⟨⟨_,_,_,_,r,e,F⟩,ok,(powered hn p (Nat.cast_nonneg _) s).raise (final_large C),b⟩

def SmallFactors : Prop :=
  ∃ (C start : ℕ), ∀ n ≥ start, ∀ hn : 513 ≤ n, ∀ d, Φ n ≤ d → d ≤ n^5 →
    ∃ (I x y k : ℕ) (chooseZ : Dyadic.Pair → Bool),
      Shape n d I x y k C ∧ SmallSeeds (traces hn d chooseZ) I x y k C

/-- The portion of D.3 needed for Section 3, including the integer costs.
In particular the constant on the first network does not depend on q. -/
theorem addition_only (supply : SmallFactors) :
    ∃ (A : ℝ) (start : ℕ), 0 ≤ A ∧
      ∀ n ≥ start, ∀ q ≥ Φ n, ∃ F : Formula, F.Valid ∧
        Shape n q F.I F.x F.y F.k A ∧ PlainCosts n q A F.list := by
  obtain ⟨C,start,h⟩ := supply
  refine ⟨finalCost C,max start (max 513 (2*(3*C+2+1))),
    le_trans (by positivity) (final_large C),?_⟩
  intro n hn q hq
  have ge : 513 ≤ n := by omega
  have p := parameters ge hq
  obtain ⟨I,x,y,k,z,s,a⟩ := h n (by omega) ge _ p.shapes.1 p.shapes.2.1
  exact plain_list ge (by omega) p s _ a

theorem plain_budgets (supply : SmallFactors) : IntegralBudgets := by
  obtain ⟨A,start,ha,choose⟩ := addition_only supply
  refine ⟨A,start,ha,fun n hn q hq => ?_⟩
  obtain ⟨F,ok,s,c⟩ := choose n hn q hq
  exact make_budget F.list ok s c.costs

theorem short_list (supply : SingleFactors) (hη : 0 < η) (half : η < 1/2) :
    ∃ (c W : ℝ), 0 < c ∧ 0 < W ∧
    ∀ᶠ L : ℝ in Filter.atTop, ∃ F : Formula, Short.{u} η L c W F :=
  ShortListScale.short_list (integral supply) hη half

end
end ThinMatmul.BudgetTransfer
