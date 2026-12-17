import GradeCenterCost
import GradeWindowList

/-! An integer-only score row for a sequence of reader windows.
One address scan serves all of the windows at the same position. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open BlockVariance
open SpareCopies ReaderPolicy ChainRows.Prefix.Machine.Space
variable {r τ m : ℕ}

open WindowPower
variable {n h : ℕ} {S : Type}

def localRun (h : ℕ) (xs : List ℕ) :=
  let u := pair h 0 xs
  let v := pair h 1 xs
  (⟨u.out ++ v.out, u.fee+v.fee⟩ : Bill (List Fraction))

theorem local_values (h : ℕ) (xs : List ℕ) :
    (localRun h xs).out = bank h false xs := by
  simp [localRun,pair,digit_eq,bank,round]

def scoreRow (h : ℕ) (xs : List ℕ) (l : List Split) (count : ℕ) :=
  let outside := centerRun l
  let inside := localRun h xs
  let copying := (8*count + xs.length + 1) * word (xs.length*(h+1)) (h+1)
  (⟨outside.out :: (List.replicate count inside.out).flatten,
    outside.fee + inside.fee + copying⟩ : Bill (List Fraction))

theorem from_windows (hm : 0 < m) (hn : 2 ≤ n) {g : S → ℚ}
    (ws : List (WindowData (E m) n r g)) (pos : 0 < τ)
    (z : Carrier (h+1) r S) (l : List Split)
    (eq : (fractionSum l).read = g z.2) :
    (scoreRow h (letters h r z.1) l ws.length).out.map Fraction.read =
      grades (stamp hm h hn ws pos) z := by
  simp only [grades,stamp,RationalStop.Timing.close,List.map_cons,Function.comp_apply]
  rw [windowList]
  simp only [scoreRow,centerRun_eq,eq,local_values,List.map_cons,List.map_flatten,List.map_replicate]

def rowFee (A : ℕ) :=
  centerCost A + ((oneDigit A + oneDigit A) + (oneDigit A + oneDigit A)) +
    (8*A+A+1) * word (A*A) A

theorem row_cost (A : ℕ) (j : addresses (h+1) r) (l : List Split) (count : ℕ)
    (hh : h+1 ≤ A) (len : r ≤ A) (num : count ≤ A) (fit : (fractionSum l).den ≤ A) :
    (scoreRow h (letters h r j) l count).fee ≤ rowFee A := by
  let xs := letters h r j
  have hx : xs.length ≤ A := (letters_len j).le.trans len
  have dig (p : ℕ) (s : p ≤ A) (b : Bool) : (digit h p b xs).fee ≤ oneDigit A :=
    digit_fee b xs hx hh s (fun x v => (letters_small j x v).trans (Nat.le_of_succ_le hh))
  have spend : (centerRun l).fee ≤ centerCost A := (centerRun_cost l fit).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.le_of_succ_le (sum_length l)).trans fit)) _)
  have a := dig 0 (Nat.zero_le _)
  have b := dig 1 (by omega)
  exact Nat.add_le_add (Nat.add_le_add spend (Nat.add_le_add (Nat.add_le_add (a true) (a false))
    (Nat.add_le_add (b true) (b false)))) (Nat.mul_le_mul
      (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 8 num) hx) 1)
      (word_le (Nat.mul_le_mul hx hh) hh))

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
