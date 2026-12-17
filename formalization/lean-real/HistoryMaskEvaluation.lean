import HistoryMaskPulse
/-! Price the complete integer residue phase for scheduled tags. The
external fee f is for supplying the per-batch slot and digit fields. -/
set_option maxHeartbeats 900000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
open IntegralAlgebra
open PackedHistory (History Batch Rank empty push)
open PackedRestriction (Tag Slot Wire Dimensions Dot tags)
open PackedDigit (Triple)
variable {B H N S m d : ℕ} {b : Batch} {l : List Batch} {p : PackedHistory.Columns}
    {u : Slot} {R : Dimensions}

theorem tag_size {t : Triple} (a : Fin 3) (b : Batch)
    (ht : t ∈ PackedDigit.Sum.schedule B) (sb : B ≤ 2^H) :
    (Word.put (index a b t)).size ≤ (3+H*4)+1 := by
  have cap : PackedDigit.Sum.modulus B ≤ 2^(3+H*4) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left sb _)
  apply Word.put_size
  obtain ⟨x,y,z⟩ := t
  unfold PackedDigit.Sum.schedule PackedDigit.copies at ht
  simp only [List.mem_filter,PackedDigit.mem_cross,PackedDigit.mem_interval] at ht
  unfold index
  dsimp only
  split
  · omega
  · split <;> omega

def measure (B : ℕ) (a : Fin 3) (u : Slot) (f : ℕ) :
    {l : List Batch} → PackedHistory.Columns → History l → Tag l → Invoice Bool
  | [],_,_,_ => ⟨true,2⟩
  | b::l,p,(r,x),(t,j) =>
    let c := code B l a p r u
    let y := Word.put (index a b t)
    let s := measure B a u f (push B p r) x j
    ⟨decide (c.val = y.val) && s.value,s.bits + f + (c.size + y.size + 8)^3⟩

theorem measure_eq (B : ℕ) (a : Fin 3) (u : Slot) (f : ℕ) (p : PackedHistory.Columns)
    (x : History l) (j : Tag l) :
    (measure B a u f p x j).value = combine B a u p x j := by
  induction l generalizing p with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨r,x⟩ := x
    obtain ⟨t,j⟩ := j
    simp only [measure,combine,Word.put,ih]
    exact congrArg (fun v => v && combine B a u (push B p r) x j) (code_ok B l a p r u t)

def charge (N H S f : ℕ) := f + (complexity N H S + (3+H*4+1) + 8)^3

theorem measure_cost {k : ℕ} (hb : 4 ≤ B) (sb : B ≤ 2^H)
    (hu : slotBound H u) (a : Fin 3) (f : ℕ) (x : History l) (j : Tag l)
    (hj : j ∈ tags B l) (hp : prior B k p) (hl : k + l.length ≤ N)
    (hs : mass l ≤ S) :
    (measure B a u f p x j).bits ≤ 2 + l.length*charge N H S f := by
  induction l generalizing k p with
  | nil => simp [measure]
  | cons b l ih =>
    obtain ⟨r,x⟩ := x
    obtain ⟨t,j⟩ := j
    rw [tags] at hj
    obtain ⟨ht,hj⟩ := PackedDigit.mem_cross.mp hj
    rw [List.length_cons] at hl
    change b.s + mass l ≤ S at hs
    have small : prior B N p := fun a i =>
      ⟨(hp a i).1.trans (by omega),(hp a i).2⟩
    have c : (code B l a p r u).size ≤ complexity N H S := by
      refine (code_size (l:=l) hb sb small hu a r (by omega)).trans ?_
      unfold complexity
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have h := Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.add_le_add c (tag_size a b ht sb)) 8) 3
    have e := ih x j hj (next hp hb r) (by omega) (by omega)
    simp only [measure,List.length_cons,Nat.succ_mul]
    unfold charge at *
    omega

theorem evaluate [DecidableEq (Wire R d)] (hm : 0 < m) (a : Fin 3)
    (point : Slot → Wire R d) (x : History l) (q : Dot) (j : Tag l) (z : Wire R d)
    (f : ℕ) (hb : 4 ≤ B) (sb : B ≤ 2^H)
    (hu : slotBound H (PackedRestriction.place B x a q)) (hj : j ∈ tags B l)
    (hl : l.length ≤ N) (hs : mass l ≤ S) :
    let v := PackedRestriction.place B x a q
    let test := measure B a v f empty x j
    (decide (point v = z) && test.value) = Recover.detect hm B a point x q j z ∧
      test.bits ≤ 2 + N * charge N H S f := by
  dsimp only
  refine ⟨?_,(measure_cost (N:=N) hb sb hu a f x j hj (begin B) (by omega) hs).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)⟩
  rw [← accepts_eq]
  simp only [measure_eq,accepts]

end ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
