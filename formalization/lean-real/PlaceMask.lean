import PlaceLoad

/-! Run the mask with computed fields, and compare the two outputs
and counters with the earlier evaluation given a price per batch. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
open PackedHistory (Batch History push)
open PackedRestriction (Slot Tag)
variable {B H S N k : ℕ} {p : PackedHistory.Columns} {u : Buffer} {l : List Batch}

def inspect (B : ℕ) (a : Fin 3) (v : Slot) (c : ℕ) :
    {l : List Batch} → Buffer → History l → Tag l → Invoice Bool
  | [],_,_,_ => ⟨true,2⟩
  | b::_,u,(r,x),(t,j) =>
    let y := Word.put (index a b t)
    let f := fetch B a v c u r x
    let e := inspect B a v c (extend B u r) x j
    ⟨decide (f.value.val = y.val) && e.value,
      e.bits+f.bits+(f.value.size+y.size+8)^3⟩

theorem inspect_le (hb : 4 ≤ B) (sb : B ≤ 2^H) (a : Fin 3) (v : Slot) (c : ℕ)
    (hp : prior B k p) (cache : Cached N H S k u p)
    (x : History l) (j : Tag l) (hl : k+l.length ≤ N) (sm : mass l ≤ S) :
    let t := inspect B a v c u x j
    let z := measure B a v (fetchFee N H S c) p x j
    t.value = z.value ∧ t.bits ≤ z.bits := by
  induction l generalizing k p u with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons b l ih =>
    obtain ⟨r,x⟩ := x
    obtain ⟨t,j⟩ := j
    change b.s + mass l ≤ S at sm
    rw [List.length_cons] at hl
    obtain ⟨val,le⟩ := fetch_ok hb sb a v c hp (by omega) cache r x (by omega) sm
    have step := extend_ok hb sb hp (by omega) cache r (by omega)
    obtain ⟨e,bound⟩ := ih (next hp hb r) step x j (by omega) (by omega)
    simp only [inspect,measure,val,e]
    exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add bound le) _⟩

end ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
