import ThinMatmul.PackedBranchParallel

/-!
# The actual parallel lift at arbitrary stride

On each residue use the direction coefficients of Appendix G.
Reading the middle quotient reverses the degree and the residue,
so both reversals are undone before applying the local lift.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.PolynomialSplit ThinMatmul.ReaderResidue
open ThinMatmul.ReaderSwap (p a1 segment segment_rev quotient quotient_row quotient_lift
  directions coeff row fits_row QuotientRows)
universe u
variable {K : Type u} [CommRing K] {m u₀ h n b c : Nat} {s : Bool}

def weave (hh : 0 < h) (x : Fin h → RowsAt K u₀ m) : RowsAt K u₀ m :=
  fun i j k => x (label hh k) i j (k/h)

omit [CommRing K] in
theorem unweave (hh : 0 < h) (x : Fin h → RowsAt K u₀ m) (r : Fin h) (i : Fin u₀) :
    samples r (weave hh x i) = x r i := by
  funext j k
  have e : label hh r.val = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
  simp only [samples,sample,weave,pos_label hh (Nat.dvd_refl h),e]
  simp only [pos,
    Nat.add_mul_div_left _ _ hh,Nat.div_eq_of_lt r.isLt,Nat.zero_add]

omit [CommRing K] in
theorem samples_ext (hh : 0 < h) {x y : Poly K} (eq : ∀ r : Fin h, sample r x = sample r y) :
    x = y := by
  funext k
  have e := congrFun (eq (label hh k)) (k/h)
  simpa only [sample,label_pos] using e

theorem read_residue (r : Fin h) (x : Rows K m) :
    sample r (read h (b*h) (c*h) x) = read 1 b c (samples r.rev x) := by
  cases m with
  | zero => rfl
  | succ m => exact sample_Q r b c x

theorem read_segment (hm : 0 < m) (x : Rows K m) (j : Fin c) :
    read 1 b c x j.val = segment b c x j.rev := by
  cases m with
  | zero => omega
  | succ m =>
    rw [segment_rev,read,Fin.val_rev,show c-1-(c-(j.val+1)) = j.val by omega]

theorem read_short (r b c : Nat) (x : Rows K m) : Short c (read r b c x) := by
  intro k hk
  cases m with
  | zero => rfl
  | succ m => simp [read,BinarySplit.Q,middle,Nat.not_lt.mpr hk]

def request (s : Bool) (z : Quotients K (n+1)) (r : Fin h) : QuotientRows K s n :=
  fun q => sample r.rev (z q.1) q.2.rev.val

def localLift (q : QuotientRows K s n) : RowsAt K (n+1) (p s n) :=
  fun i => row (directions (coeff q)) i

theorem local_read (hn : 0 < n) (q : QuotientRows K s n) (i : Fin (n+1)) (j : Fin (a1 s n)) :
    read 1 n (a1 s n) (localLift q i) j.val = q (i,j.rev) := by
  rw [read_segment (Nat.lt_trans hn (ReaderSwap.apart hn)),localLift,← quotient_row,
    quotient_lift hn]

def send (s : Bool) (hh : 0 < h) (z : Quotients K (n+1)) : RowsAt K (n+1) (p s n) :=
  weave hh (fun r => localLift (request s z r))

theorem send_fits (s : Bool) (hh : 0 < h) (z : Quotients K (n+1)) :
    Bound (n*h+h) (send s hh z) := by
  intro i j k hk
  have e : n+1 ≤ k/h := (Nat.le_div_iff_mul_le hh).mpr (by rw [Nat.succ_mul]; exact hk)
  exact fits_row (directions (coeff (request s z (label hh k)))) i j _ e

theorem send_read (hn : 0 < n) (hh : 0 < h) (z : Quotients K (n+1))
    (hz : ShortAt (a1 s n*h) z) :
    exchange h (n*h) (a1 s n*h) (send s hh z) = z := by
  funext i
  apply samples_ext hh
  intro r
  rw [exchange,read_residue,send,unweave]
  funext k
  by_cases hk : k < a1 s n
  · exact (local_read hn (request s z r.rev) i ⟨k,hk⟩).trans
      (by simp [request])
  · rw [read_short _ _ _ _ _ (by omega),sample_short r (hz i) _ (by omega)]

def directionLift (K : Type u) [CommRing K] (s : Bool) (hn : 0 < n) (hh : 0 < h) :
    Lift K (n+1) (p s n) h (n*h) (a1 s n*h) where
  put := send s hh
  fit z _ := send_fits s hh z
  readback := send_read hn hh

end ThinMatmul.PackedBranch.Parallel
