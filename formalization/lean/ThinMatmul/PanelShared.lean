import ThinMatmul.PanelMarginals
import ThinMatmul.MarkedRows

/-!
# Shared marginal scans for the panel construction

Take the marked fraction 1/8, marking just the sum port of the digit
network. The same packet code works in both directions for every
batch size at least the digit length.
-/

namespace ThinMatmul.Panel
open Lean.Grind ThinMatmul.PacketRecovery ThinMatmul.WeightedRows
universe u
variable {D : Type} {d B : Nat} {K : Type u} [CommRing K] [DecidableEq D]
  (alpha : Schedule D) (nd : alpha.entries.Nodup)

def sharedScanner (B : Nat) (C : MarkedRows.Code K 1 8 d) : Scanner alpha d B K where
  forward X i k := allBatches (digitNetwork alpha nd K) Option.isNone 1 8 C.E C.C C.pos
    (fun j => unlist (X j)) i (List.ofFn k)
  backward Y i x := reverseAll (digitNetwork alpha nd K) Option.isNone 1 8 C.E C.C C.pos
    (fun j => unlist (Y j)) i (List.ofFn x)
  forwardCost := allCost (digitNetwork alpha nd K) Option.isNone 1 8 C.E B
  backwardCost := reverseAllCost (digitNetwork alpha nd K) Option.isNone 1 8 C.E B

theorem shared_scanner (large : 16^8 ≤ alpha.size) (hd : 0 < d) (many : d ≤ B) :
    ∃ C : MarkedRows.Code K 1 8 d, (sharedScanner alpha nd B C).Valid 1000000000 := by
  obtain ⟨hm,hr⟩ := option_letters alpha
  have gap : 16^8 * (options alpha).entries.countP Option.isNone ^ 1 ≤ alpha.size ^ 1 := by
    simpa [hr] using large
  obtain ⟨C,ok⟩ := MarkedRows.marked_rows (digitNetwork alpha nd K) Option.isNone
    (a := 1) (b := 8) (L := 2) (by decide) (by decide) hd hm gap (by decide)
    (Nat.le_of_eq (digit_cost alpha nd))
  obtain ⟨_,fc,bc,f,b⟩ := ok B many
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_one] at fc
    exact Nat.le_trans fc (by
      change _ * 8 * B * alpha.size^d * 2 ≤ _
      grind)
  · rw [Nat.mul_one] at bc
    exact Nat.le_trans bc (by
      change _ * 8 * B * alpha.size^d * 2 ≤ _
      grind)
  · intro X i k hk
    exact (f (fun j => unlist (X j)) i (List.ofFn k) (by simp) ((marked alpha k).mp hk)).trans
      (digit_forward alpha nd (X i) k)
  · intro Y i x
    have hx : List.ofFn x ∈ words alpha.entries d :=
      (mem_words _ _ _).mpr ⟨by simp, fun j _ => alpha.covers j⟩
    exact (b (fun j => unlist (Y j)) i (List.ofFn x) hx).trans
      (digit_reverse alpha nd (Y i) x)

end ThinMatmul.Panel
