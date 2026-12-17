import ThinMatmul.MultiHistory
import ThinMatmul.MultiPorts

/-! An explicit formula for the independent products at the end of
a history. The term count uses only the initial dimensions.
No input or output maps are required of the caller. -/
namespace ThinMatmul.MultiState
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiTerminal
universe u
variable {K : Type u} [Field K] {d b k : Nat}

structure Plan (K : Type u) [Field K] (d b k : Nat) where
  count : Nat
  start : Config count
  finish : Config count
  lengths : Fin count → Nat
  large : ∀ i, (start.factors i).need ≤ lengths i
  points : ∀ i, Fin (lengths i) → K
  different : ∀ i, Function.Injective (points i)
  steps : History K start finish
  copies : d ≤ finish.copies
  columns : b ≤ finish.xy
  rows : b ≤ finish.zx
  width : k ≤ finish.yz
  positive : ∀ i, 0 < (finish.factors i).x ∧ 0 < (finish.factors i).y ∧ 0 < (finish.factors i).z

namespace Plan
variable (p : Plan K d b k)
def cost := History.cost p.start p.lengths

noncomputable def solve : Rank (MultiTerminal.copies K d b k) :=
  (p.steps.formula p.lengths p.large p.points p.different).restrict
    (crop p.finish p.copies p.columns p.rows p.width p.positive)

theorem terms : p.solve.terms = p.cost := p.steps.terms p.lengths p.large p.points p.different

theorem correct (x : Copies.XIndex d b → K) (y : Copies.YIndex d b k → K)
    (o : Copies.YIndex d b k) :
    ScanCircuit.sumOn (List.finRange p.solve.terms) (fun w => output p.solve o w *
      (first p.solve x w * Transpose.pairing (Copies.schedule d b k).entries
        (right p.solve w) y)) = Copies.Formula.target o x y :=
  evaluate p.solve x y o
end Plan
end ThinMatmul.MultiState
