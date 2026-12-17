import PlaceFields

/-! Build the argument list in the same order as the algebraic mask.
The width search and every generation of a field appear in the sum. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
open PackedHistory (Batch Rank History)
open PackedRestriction (Slot)
open LiveCap.Computed.Unrank
open Word
variable {b : Batch} {B H S N k i : ℕ} {p : PackedHistory.Columns} {u : Buffer}
  {l : List Batch}

def fetch (B : ℕ) (a : Fin 3) (v : Slot) (c : ℕ) (u : Buffer)
    (r : Rank b) (x : History l) : Invoice Word :=
  let f := rise b.s b.k
  let w := seek B f.value b.s
  let t := (List.range w.value).map (prepare B a v c u r x)
  ⟨encoded (put B) a b (t.map Invoice.value),
    f.ops*(2*b.s+1)^2+w.bits+12 + (t.map Invoice.bits).sum⟩

def fetchFee (N H S c : ℕ) := sliceFee H S + S * prepareFee N H S c

theorem fetch_ok (hb : 4 ≤ B) (sb : B ≤ 2^H) (a : Fin 3) (v : Slot) (c : ℕ)
    (hp : prior B k p) (hk : k ≤ N) (cache : Cached N H S k u p)
    (r : Rank b) (x : History l) (hl : l.length ≤ N) (sm : b.s+mass l ≤ S) :
    (fetch B a v c u r x).value = code B l a p r v ∧
    (fetch B a v c u r x).bits ≤ fetchFee N H S c := by
  have e : (seek B (rise b.s b.k).value b.s).value = PackedHistory.width B b := by
    rw [seek_eq,rise_eq];rfl
  have bound := (slice_le hb sb a 0 r (show b.s ≤ S by omega)).1
  have w : (rise b.s b.k).ops*(2*b.s+1)^2 + (seek B (rise b.s b.k).value b.s).bits+12 ≤
      sliceFee H S := by
    simp only [slice] at bound
    split at bound
    · exact (Nat.le_add_right ..).trans bound
    · exact bound
  simp only [fetch,e]
  constructor
  · simp only [code,List.map_map,Function.comp_def,prepare_eq B a v c cache r x]
  apply Nat.add_le_add w
  refine List.sum_le_length_nsmul _ (prepareFee N H S c) (fun y hy => ?_) |>.trans ?_
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    exact prepare_le hb sb a v c hp hk cache r x (List.mem_range.mp hj) hl sm
  rw [List.length_map,List.length_map,List.length_range,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((PackedHistory.width_spec hb b).1.trans (by omega))

end ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
