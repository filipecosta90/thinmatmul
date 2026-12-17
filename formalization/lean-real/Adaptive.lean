import ListGeometry

/-! A policy carries the tilt bound used by the clock, including in every replay. -/
namespace ThinMatmul
open SingleRun BudgetTransfer
noncomputable section

structure Adaptive where
  M : ℕ → ℕ
  hm : ∀ n, M n ^ 2 ≤ n
  pick : Dyadic.Pair → Bool

namespace Adaptive
instance : CoeFun Adaptive (fun _ => Dyadic.Pair → Bool) := ⟨pick⟩

abbrev cfg (n : ℕ) (z : Adaptive) : RunClock.Config := ⟨n,z.M n,z.pick⟩
def zero (z : Dyadic.Pair → Bool) : Adaptive := ⟨fun _ => 0,by simp,z⟩

def traces {n : ℕ} (hn : 513 ≤ n) (d : ℕ) (z : Adaptive) : Three n d (z.M n) :=
  let c := cfg n z
  let run := fun s => c.runTrace (show 257 ≤ n by omega) (z.hm n) s
    (firstRanks (c.run s))
  ⟨run (first n d),run (second n d),run (last n d)⟩

end Adaptive
end
end ThinMatmul
