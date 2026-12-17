import TossMGF
import TossFix
import FineBlocks

/-! The fine schedule gives unit duration per interval and a bounded
sum of squares for the exponential tests. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ThinMatmul.Border.Tail.Toss
open Real
noncomputable section
open Occupancy (duration occupy)
open Gains (A B)
variable {ρ t a x y : ℝ} {ts : List ℝ}

variable {n : ℕ}

theorem fine (hn : 2≤n) (lo : 0≤ρ) (hi : ρ≤1) : Fine ρ n (times n) := by
  obtain ⟨⟨bs,sz,eq,ok⟩,sq⟩ := blocks n hn
  refine ⟨lo,hi,?_,?_,sq⟩
  · intro t ht
    rw [times,← eq,List.mem_flatten] at ht
    obtain ⟨l,hl,p⟩ := ht
    exact ⟨lo,hi,(ok l hl).1 t p |>.1,(ok l hl).1 t p |>.2⟩
  · rw [times,← eq,← sz]
    clear eq sq hn sz
    induction bs with
    | nil => simp [length]
    | cons t ts ih =>
      have p := (ok t List.mem_cons_self).2.1
      have q := ih (fun i h => ok i (List.mem_cons_of_mem _ h))
      simp only [length,List.flatten_cons,List.map_append,List.sum_append,List.length_cons,
        Nat.cast_succ] at q ⊢
      rw [p,q,add_comm]

end
end ThinMatmul.Border.Tail.Toss
