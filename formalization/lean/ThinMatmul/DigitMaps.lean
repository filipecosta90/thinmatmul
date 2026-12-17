import ThinMatmul.PowerFormula

/-!
The vector maps of Section 3 computed one digit at a time. At a branch
of the recursion tabulate the remaining digits once per input letter,
then apply the matrix to each resulting column.
-/
namespace ThinMatmul.PowerFormula.DigitMap
open Lean.Grind ThinMatmul.ScanCircuit ThinMatmul.WeightedRows

universe u
variable {I J : Type} {K : Type u}
variable (rows : List I) (cols : List J) (A : I → J → K)
variable [CommRing K] [DecidableEq I] [DecidableEq J]

def run : Nat → (List J → K) → List I → K
  | 0, x => fun _ => x []
  | d+1, x =>
    let tails := cols.map (fun j => (j, run d (fun s => x (j::s))))
    let table := (words rows (d+1)).map (fun word =>
      (word, match word with
       | [] => 0
       | i::is => ScanCircuit.dot cols A i (fun j => lookup j (fun _ => 0) tails is)))
    fun w => lookup w 0 table

theorem run_correct (d : Nat) (x : List J → K) (w : List I) (h : w ∈ words rows d) :
    run rows cols A d x w = tensor cols A w x := by
  induction d generalizing x w with
  | zero => rw [List.eq_nil_of_length_eq_zero ((mem_words _ _ _).mp h).1]; rfl
  | succ d ih =>
    have hm := (mem_words _ _ _).mp h
    cases w with
    | nil => simp at hm
    | cons i is =>
      have tail : is ∈ words rows d := (mem_words _ _ _).mpr
        ⟨Nat.succ.inj hm.1, fun a ha => hm.2 a (by simp [ha])⟩
      rw [run]
      simp only [lookup_map _ _ _ h]
      rw [tensor]
      unfold ScanCircuit.dot sumOn
      apply congrArg List.sum
      apply List.map_congr_left
      intro j hj
      dsimp only
      rw [lookup_map _ (fun j => run rows cols A d (fun s => x (j::s))) _ hj,
          ih _ is tail]

omit [CommRing K] [DecidableEq I] [DecidableEq J] in
def cost : Nat → Nat
  | 0 => 0
  | d+1 => cols.length * cost d + (words rows (d+1)).length * (2*cols.length)

omit [CommRing K] [DecidableEq I] [DecidableEq J] in
theorem cost_bound {s : Nat} (hr : rows.length ≤ s) (hc : cols.length ≤ s) (d : Nat) :
    cost rows cols d ≤ 2 * cols.length * d * s^d := by
  induction d with
  | zero => simp [cost]
  | succ d ih =>
    rw [cost, words_length]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul hc ih)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr (d+1))))
    rw [Nat.pow_succ]
    grind

end ThinMatmul.PowerFormula.DigitMap
