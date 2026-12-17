import PlaceStream

/-! Each packed coordinate can be regenerated from the list of ranks
without assuming the higher and lower digits have been tabulated. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
open PackedHistory (Batch Rank History width digit stream chunk empty numbers)
open PackedDigit (Allowed value)
open Word
variable {l : List Batch} {B H N S : ℕ}

def packDigits (B : ℕ) : List ℤ → Word
  | [] => put 0
  | v::t => plus (times (put v) (power (put B) t.length)) (packDigits B t)

theorem packDigits_eq (B : ℕ) (w : List ℤ) : (packDigits B w).val = value B w := by
  induction w with
  | nil => rfl
  | cons v w ih => simp only [packDigits,plus,times,power_val,put,ih,value]

def termFee (H N : ℕ) := (H+1+1)*N + H + 4
def packSize (H N : ℕ) := N*termFee H N + 1

theorem packDigits_le {w : List ℤ} (sb : B ≤ 2^H) (len : w.length ≤ N)
    (ha : ∀ x ∈ w, Allowed B x) :
    (packDigits B w).size ≤ w.length*termFee H N + 1 := by
  have v : (put B).size ≤ H+1 := put_size (by rw [Int.natAbs_natCast];omega)
  induction w with
  | nil => simp only [packDigits,List.length_nil,Nat.zero_mul,Nat.zero_add];rfl
  | cons x w ih =>
    rw [List.length_cons] at len
    have r : (put x).size ≤ H+1 := by
      have e := ha _ List.mem_cons_self
      unfold Allowed at e
      apply put_size
      omega
    have e := Nat.mul_le_mul (Nat.add_le_add_right v 1) (show w.length ≤ N by omega)
    have z := ih (by omega) (fun a h => ha a (List.mem_cons_of_mem _ h))
    rw [List.length_cons,Nat.succ_mul]
    simp only [packDigits,plus,times,power_size]
    have c : (put x).size + ((put B).size+1)*w.length + 3 ≤ termFee H N := by
      unfold termFee
      omega
    omega

def ticket (B : ℕ) (x : History l) (a : Fin 3) (i : ℕ) :=
  let u := read B a i x
  let t := packDigits B u.value
  (t,u.bits + t.size^3)

def ticketPrice (H N S : ℕ) := N*sliceFee H S+1+(packSize H N)^3

theorem ticket_ok (hb : 4 ≤ B) (sb : B ≤ 2^H) (x : History l) (a : Fin 3) (i : ℕ)
    (hl : l.length ≤ N) (sm : mass l ≤ S) :
    (ticket B x a i).1.val = numbers B empty x a i ∧
    (ticket B x a i).1.size ≤ packSize H N ∧
    (ticket B x a i).2 ≤ ticketPrice H N S := by
  have len : (stream B x a i).length ≤ N := by
    rw [PackedHistory.stream_length]
    exact List.countP_le_length.trans hl
  have p : (packDigits B (stream B x a i)).size ≤ packSize H N :=
    (packDigits_le sb len (PackedHistory.stream_allowed hb x a i)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _)
  simp only [ticket,read_eq]
  exact ⟨packDigits_eq B _,p,Nat.add_le_add ((read_le hb sb x a i sm).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _)) (Nat.pow_le_pow_left p _)⟩

end ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
