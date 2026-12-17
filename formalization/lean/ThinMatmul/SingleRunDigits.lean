import ThinMatmul.SingleRunScale
import ThinMatmul.PackedRestrictionRows
import ThinMatmul.PackedHistoryWidth

/-!
# Packing an adaptive group on one run

The policy is allowed to choose different active roots for different earlier
ranks. Distinctness of active roots bounds each batch by the size of this run.
-/
namespace ThinMatmul.SingleRun
open Population PackedHistory
variable {s n d B D : Nat} {bs : List Batch} {b : Batch}

theorem active_bound (p : Policy (Fin s) bs) : ∀ b ∈ bs, b.s ≤ s := by
  induction bs with
  | nil => simp
  | cons a bs ih =>
    obtain ⟨A,next⟩ := p
    intro b hb
    rcases List.mem_cons.mp hb with rfl | h
    · rw [← A.size]
      have e : (List.finRange s).length = s := List.length_finRange
      apply Nat.le_trans _ (Nat.le_of_eq e)
      exact A.distinct.length_le_of_subset fun x _ => List.mem_finRange _
    · exact ih (next []) b h

def radix (n : Nat) := 2^(40*ell n)

theorem radix_size (n : Nat) : 4 ≤ radix n ∧ 2*n^5 ≤ radix n := by
  have hp := ell_pos n
  refine ⟨Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 40*ell n by omega),?_⟩
  calc
    _ ≤ 2*(2^ell n)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ell_lower _) _)
    _ = 2^(ell n*5+1) := by rw [← Nat.pow_mul,Nat.pow_succ,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem small_batch (hn : 8 ≤ n) (hd : n ≤ d) (hu : d ≤ n^5)
    (run : s ∈ sizes n d) (p : Policy (Fin s) bs) : ∀ b ∈ bs, b.s ≤ radix n :=
  fun b h => Nat.le_trans (active_bound p b h) (Nat.le_trans (members hn hd run).2
    (Nat.le_trans (Nat.mul_le_mul_left _ hu) (radix_size n).2))

theorem digit_room (hn : 8 ≤ n) (hd : n ≤ d) (hu : d ≤ n^5)
    (run : s ∈ sizes n d) (p : Policy (Fin s) bs) (mem : b ∈ bs) :
    let j := width (radix n) b
    j ≤ s ∧ j ≤ 2*d ∧ j ≤ radix n ∧ (j = 0 ↔ b.M = 1) ∧
    b.M ≤ 2^(40*ell n*j) ∧ 2^(40*ell n*j) ≤ 2^(8+40*ell n)*b.M := by
  have hb := (radix_size n).1
  have h := (width_spec hb b).1
  have hs := Nat.le_trans h (active_bound p b mem)
  have he := Nat.le_trans h (small_batch hn hd hu run p b mem)
  exact ⟨hs,Nat.le_trans hs (members hn hd run).2,he,forced hb b,bit_capacity hb b he⟩

/-- The same upper limit on the number of columns is used for each held leg.
Unused columns have empty digit streams. -/
def columns (B : Nat) : List Batch → Nat
  | [] => 0
  | b::l => max (width B b) (columns B l)

theorem columns_spec :
    PackedRestriction.Wide B bs D ↔ columns B bs ≤ D := by
  unfold PackedRestriction.Wide
  induction bs with
  | nil => simp [columns]
  | cons b l ih => simp [columns,ih,Nat.max_le]

theorem columns_le (hb : 4 ≤ B) (p : Policy (Fin s) bs) : columns B bs ≤ s :=
  columns_spec.mp fun b h => Nat.le_trans (width_spec hb b).1 (active_bound p b h)

end ThinMatmul.SingleRun
