import PlaceSlot

/-! Incremental prefix columns. The right-hand digits are read from
the remaining history. Reading a prefix does not materialize unrelated
columns. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
open PackedHistory (Batch Rank History Columns empty push)
open Word
variable {b : Batch} {B H S N : ℕ} {p : PackedHistory.Columns}

abbrev Buffer := Fin 3 → ℕ → Invoice (List ℤ)

def start : Buffer := fun _ _ => ⟨[],1⟩

def extend (B : ℕ) (u : Buffer) (r : Rank b) : Buffer := fun a i =>
  let t := u a i
  let v := slice B a i r
  ⟨t.value ++ v.value, t.bits + v.bits + t.value.length + 4⟩

def readFee (N H S : ℕ) := sliceFee H S + N + 4

def Cached (N H S k : ℕ) (u : Buffer) (p : PackedHistory.Columns) : Prop :=
  ∀ a i, (u a i).value = p a i ∧ (u a i).bits ≤ 1+k*readFee N H S

theorem origin (N H S : ℕ) : Cached N H S 0 start empty :=
  fun _ _ => ⟨rfl,Nat.le_add_right ..⟩

theorem extend_ok {k : ℕ} {u : Buffer} (hb : 4 ≤ B) (sb : B ≤ 2^H)
    (hp : prior B k p) (hk : k ≤ N) (cache : Cached N H S k u p)
    (r : Rank b) (sm : b.s ≤ S) : Cached N H S (k+1) (extend B u r) (push B p r) := by
  intro a i
  obtain ⟨e,h⟩ := cache a i
  have w := (hp a i).1.trans hk
  have t := (slice_le hb sb a i r sm).1
  simp only [extend,push,e,slice_eq,Nat.succ_mul]
  have v : (slice B a i r).bits + (p a i).length + 4 ≤ readFee N H S := by
    unfold readFee; omega
  exact ⟨trivial,by omega⟩

end ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
