import PlaceRank

/-! Reconstruct a column of recorded rank digits by scanning the
history in order. The counter for widths uses the product recurrence
for binomial coefficients, including the peak before division. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
open PackedHistory (Batch Rank History width digit stream chunk)
open LiveCap.Computed.Unrank
variable {l : List Batch} {b : Batch} {B H S : ℕ}

def slice (B : ℕ) (a : Fin 3) (i : ℕ) (r : Rank b) : Invoice (List ℤ) :=
  let c := rise b.s b.k
  let w := seek B c.value b.s
  let bits := c.ops*(2*b.s+1)^2+w.bits+12
  if a = b.held ∧ i < w.value then
    let d := rankDigit B r i
    ⟨[d.val],bits+d.size^3⟩
  else ⟨[],bits⟩

theorem slice_eq (B : ℕ) (a : Fin 3) (i : ℕ) (r : Rank b) :
    (slice B a i r).value = chunk B r a i := by
  simp only [slice,seek_eq,rise_eq,chunk,width,Batch.M]
  split <;> rename_i e <;> simp [e,rankDigit_val]

def sliceFee (H S : ℕ) := (6*S+2)*(2*S+1)^2 + (S*(fieldSize H S)^3+1) + 12 +
  (fieldSize H S)^3

theorem slice_le (hb : 4 ≤ B) (sb : B ≤ 2^H) (a : Fin 3) (i : ℕ) (r : Rank b)
    (sm : b.s ≤ S) : (slice B a i r).bits ≤ sliceFee H S ∧
      (rise b.s b.k).peak ≤ 2^(2*S) := by
  have c := rise_cost b.s b.k b.fit
  have w := seek_le sb ((PackedHistory.bin_le b.s b.k).trans
    (Nat.pow_le_pow_right (by decide) sm)) sm
  have u := Nat.mul_le_mul (show (rise b.s b.k).ops ≤ 6*S+2 by
      rw [c.1];have := b.fit;omega)
    (Nat.pow_le_pow_left (show 2*b.s+1 ≤ 2*S+1 by omega) 2)
  have t := w.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ sm) 1)
  refine ⟨?_,c.2.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  simp only [slice,rise_eq,sliceFee]
  split
  · rename_i e
    have l : i < width B b := by rw [seek_eq] at e;exact e.2
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add u t) _)
      (Nat.pow_le_pow_left (rankDigit_size sb r sm l hb) 3)
  · exact (Nat.add_le_add_right (Nat.add_le_add u t) _).trans (Nat.le_add_right ..)

def read (B : ℕ) (a : Fin 3) (i : ℕ) : {l : List Batch} → History l → Invoice (List ℤ)
  | [],_ => ⟨[],1⟩
  | _::_,(r,x) =>
    let u := slice B a i r
    let t := read B a i x
    ⟨u.value ++ t.value, u.bits + t.bits⟩

theorem read_eq (B : ℕ) (x : History l) (a : Fin 3) (i : ℕ) :
    (read B a i x).value = stream B x a i := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨r,t⟩ := x
    simp only [read,slice_eq,ih,stream]

theorem read_le (hb : 4 ≤ B) (sb : B ≤ 2^H) (x : History l) (a : Fin 3) (i : ℕ)
    (sm : mass l ≤ S) : (read B a i x).bits ≤ l.length*sliceFee H S+1 := by
  induction l with
  | nil => simp [read]
  | cons b l ih =>
    obtain ⟨r,t⟩ := x
    change b.s + mass l ≤ S at sm
    simp only [read,List.length_cons,Nat.succ_mul]
    have e := (slice_le hb sb a i r (show b.s ≤ S by omega)).1
    have h := ih t (by omega)
    omega

end ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
