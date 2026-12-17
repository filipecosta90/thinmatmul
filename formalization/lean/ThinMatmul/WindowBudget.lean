import ThinMatmul.WindowBlockExecution

/-!
# The parameter sum with both signed permutations tested

The executable reader compiler gives every window eight intervals,
including the two zero grades. We account for the extra four units
of parameter per window explicitly. Transform tests are unchanged.
-/
namespace ThinMatmul.BlockVariance
open Lean.Grind Std
open ThinMatmul.Population (ell ell_pos)
open ThinMatmul.Dyadic (level)
open ThinMatmul.WindowPower (Tape budget)
universe u v w
variable {n d C k : Nat} {I : Type w}

theorem per_block {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]
    {l : List (Reader K n)} (bias : Layer.Bias A) (h : Nat) (hn : 2 ≤ n)
    (ws : List (Reader.Stage l)) (hk : 0 < k) :
    budget (Reader.Stage.intervals bias h hn ws hk) = 2*k + 16*ws.length := by
  rw [Reader.Stage.intervals,Tape.block_budget _ _ _ (Reader.Stage.eight bias h hn ws),
    Reader.Stage.program,List.length_map]

def costs (k : Nat) (lengths : List Nat) := lengths.map (fun r => 2*k + 16*r)

theorem costs_sum (lengths : List Nat) :
    (costs k lengths).sum = 2*lengths.length*k + 16*lengths.sum := by
  induction lengths with
  | nil => simp [costs]
  | cons a l ih =>
    change (2*k+16*a)+(costs k l).sum = _
    rw [ih,List.length_cons,List.sum_cons]
    grind

theorem padded_sum (hn : 513 ≤ n) (hd : 0 < d)
    (lengths : List Nat)
    (blocks : lengths.length ≤ 6*(splitBlocks n (level n) (sigma n) (ell n)).length)
    (wins : lengths.sum ≤ 6*(windows n (level n) (sigma n) (ell n)).length)
    (stages : List (List I)) (number : stages.length * sigma n ≤ C*n)
    (factors : stages.flatten.length ≤ C*n*d) :
    ((costs (ell n) lengths).sum + (transformTests d (sigma n) stages).sum) * ell n ≤
      (528 + 24*C)*n := by
  have step := (parameters hn).2.1
  have fit := (parameters hn).2.2
  have hk := ell_pos n
  have x := Nat.le_trans (Nat.mul_le_mul_right ((ell n)^2) blocks)
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 6 (split_count hk step fit (level n)))
  have y := Nat.le_trans (Nat.mul_le_mul_right (ell n) wins)
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 6 (windows_count hk step fit (level n)))
  have z := transforms_weight hk step hd stages number factors
  rw [costs_sum,Nat.add_mul,Nat.add_mul,Nat.add_mul,
    Nat.mul_assoc (2*lengths.length),Nat.mul_assoc 2,Nat.mul_assoc 16]
  rw [Nat.pow_two] at x
  omega

end ThinMatmul.BlockVariance
