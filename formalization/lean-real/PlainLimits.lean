import IntegralPlain
import BudgetTransfer

/-! Arithmetic budgets for the three ordinary addition and subtraction networks. -/
namespace ThinMatmul.BudgetTransfer
open ShortListScale IntegralList GroupedCopies GroupedRect.Combine
open IntegerGates SmoothOrders IntegralPlain
open Population (ell)
noncomputable section
variable {n q I x y k : ℕ} {A : ℝ}

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def limits (n q I x y : ℕ) (A : ℝ) : IntegralPlain.Budget where
  products := ⌊area I x y * factor A q⌋₊
  extra := ⌊area I x y * factor A (Φ n) * savingFactor n q⌋₊
  exponent := ⌊factor A q⌋₊
  allowed u v := q ≤ u*v
  first u v := ⌊(u:ℝ)*v*area I x y * factor A (Φ n)⌋₊
  right := ⌊area I x y * factor A q⌋₊
  decode := ⌊area I x y * factor A q⌋₊
  leftBits := ⌊factor A (Φ n)⌋₊
  rightBits := ⌊factor A q⌋₊
  outputBits := ⌊factor A q⌋₊

structure PlainCosts (n q : ℕ) (A : ℝ) {r e : ℕ}
    (F : ListForm ℤ (Target I x y k) r e) : Prop where
  terms : (r:ℝ) ≤ area I x y * factor A q
  extra : (e:ℝ) ≤ area I x y * factor A (Φ n) * savingFactor n q
  networks : ∀ a b : ℕ, q ≤ a*b → ∃ G : Batch F a b,
    Plain G.first.gates ∧ Plain G.right.gates ∧ Plain G.decode.gates ∧
    (G.first.cost:ℝ) ≤ (a:ℝ)*b*area I x y*factor A (Φ n) ∧
    (G.right.cost:ℝ)+G.decode.cost ≤ area I x y*factor A q

theorem PlainCosts.costs {r e : ℕ} {F : ListForm ℤ (Target I x y k) r e}
    (P : PlainCosts n q A F) : Costs n q A F := by
  refine ⟨P.terms,P.extra,fun a b h => ?_⟩
  obtain ⟨G,_,_,_,hc⟩ := P.networks a b h
  exact ⟨G,hc⟩

end
end ThinMatmul.BudgetTransfer
