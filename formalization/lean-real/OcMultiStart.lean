import OcShortfall
import TossFix
import FineBlocks

/-! Restart the label at X on each new root. Durations add across
roots, although the dyadic mesh is chosen afresh on every root. -/
set_option autoImplicit false
noncomputable section
namespace ThinMatmul.Border.Occupancy

def multi : List ℕ → (ℝ → ℝ) → ℝ
  | [], F => F 0
  | n::ns, F => occupy (Tail.Toss.times n) false (fun u => multi ns (fun v => F (u+v)))

theorem unit_blocks (n : ℕ) : ∃ bs : List (List ℝ), bs.length = n ∧
    bs.flatten = Tail.Toss.times n ∧ ∀ l ∈ bs, valid l :=
  Tail.Toss.partition ((n-1).log2+1) n

end ThinMatmul.Border.Occupancy
end
