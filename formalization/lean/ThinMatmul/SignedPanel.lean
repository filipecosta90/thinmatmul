import ThinMatmul.SignedPanelReads
import ThinMatmul.SignedScanRun

/-!
A shared panel implementation with an explicit additive realization
for every dense decoder in both marginal scans. The digit network and
its transpose use no scaling gates. All other linear operations are
sums, scatter additions and the signed forms counted in SignedPanelReads.
-/
namespace ThinMatmul.Panel
open Lean.Grind ThinMatmul.DisjointRecovery ThinMatmul.SignedPacket
open ThinMatmul.PacketRecovery ThinMatmul.WeightedRows
universe u
variable {D : Type} {d B : Nat} {K : Type u} [CommRing K] [DecidableEq D]
  (alpha : Schedule D) (nd : alpha.entries.Nodup)

omit [CommRing K] in
theorem digit_additive : Additive (digitNetwork alpha nd K) ∧
    Additive (digitNetwork alpha nd K).transpose := by
  suffices h : Additive (digitNetwork alpha nd K) from ⟨h,additive_transpose _ h⟩
  intro g hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  trivial

theorem signed_scanner (large : 16^8 ≤ alpha.size) (hd : 0 < d) (many : d ≤ B) :
    ∃ c : MarkedRows.Code K 1 8 d,
      (sharedScanner alpha nd B c).Valid 1000000000 ∧ Realized c := by
  obtain ⟨hm,hr⟩ := option_letters alpha
  have gap : 16^8 * (options alpha).entries.countP Option.isNone ^ 1 ≤ alpha.size ^ 1 := by
    simpa [hr] using large
  obtain ⟨C,signed,_,ok⟩ := SignedPacket.marked_rows (digitNetwork alpha nd K) Option.isNone
    (a := 1) (b := 8) (L := 2) (by decide) (by decide) hd hm gap (by decide)
    (Nat.le_of_eq (digit_cost alpha nd)) (digit_additive ..).1
  obtain ⟨_,fc,bc,f,b⟩ := ok B many
  refine ⟨C,⟨?_,?_,?_,?_⟩,signed⟩
  · rw [Nat.mul_one] at fc
    exact Nat.le_trans fc (by change _ * 8 * B * alpha.size^d * 2 ≤ _; grind)
  · rw [Nat.mul_one] at bc
    exact Nat.le_trans bc (by change _ * 8 * B * alpha.size^d * 2 ≤ _; grind)
  · intro X i k hk
    exact (f (fun j => unlist (X j)) i (List.ofFn k) (by simp) ((marked alpha k).mp hk)).trans
      (digit_forward alpha nd (X i) k)
  · intro Y i x
    have hx : List.ofFn x ∈ words alpha.entries d :=
      (mem_words _ _ _).mpr ⟨by simp, fun j _ => alpha.covers j⟩
    exact (b (fun j => unlist (Y j)) i (List.ofFn x) hx).trans
      (digit_reverse alpha nd (Y i) x)

namespace Batch
variable {Q s n : Nat} {R : Batch Q s n}

structure Pair.Signed (P : R.Pair K) : Prop where
  first : Realized P.first
  second : Realized P.second
  digits : Additive (digitNetwork R.alpha R.nd K)
  transpose : Additive (digitNetwork R.alpha R.nd K).transpose
  reads : ∀ i, R.occurrences i ≤ Q
  recovery : R.recoveryCost ≤ 3 * (Q * (s * Q))

theorem Ready.signed_codes (r : R.Ready) : ∃ P : R.Pair K, P.Valid ∧ P.Signed := by
  obtain ⟨c,hc,sc⟩ := signed_scanner (K := K) R.alpha R.nd r.large R.sep.1
    (B := (indices R.alpha R.d).length) (by rw [indices_size,r.full]; exact r.dims.1)
  have dp : 0 < R.d := by have := r.size; have := R.sep.1; omega
  obtain ⟨e,he,se⟩ := signed_scanner (K := K) R.alpha R.nd r.large dp
    (Nat.le_trans r.dims.2.1 r.storage_length.1)
  obtain ⟨a,b⟩ := digit_additive (K := K) R.alpha R.nd
  exact ⟨⟨c,e⟩,⟨hc,he⟩,sc,se,a,b,r.per_block,r.signed_recovery⟩

end Batch

def Fast.Signed {a b n : Nat} {R : Plan a b n} (F : Fast K R) : Prop :=
  match F with
  | .direct => True
  | .tiled _ P => P.Signed

end ThinMatmul.Panel
