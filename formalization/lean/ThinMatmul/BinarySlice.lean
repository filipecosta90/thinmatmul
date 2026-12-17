import ThinMatmul.BinaryRead

/-! Lemma B.1 on matrix entries, followed by the two-label restriction
of companion Lemma D.1. There are p+1 parent and p+2 ordinary dot positions.
The held length is a+1. -/
namespace ThinMatmul.BinarySplit
open Lean.Grind ThinMatmul.PolynomialSplit ThinMatmul.Panel
open ThinMatmul.Interpolate (Local sourceLength targetLength unitPoly short_unit child shift_unit)
open ThinMatmul.BatchRestriction (Cell cells coefficient shifted_sum cells_nd shifted impulse)
universe u
variable {K : Type u} [CommRing K] {p a b c r t : Nat}

def single (x : Local (p+2)) : Rows K (p+2) :=
  fun i => if i = x.1 then unitPoly x.2 else 0

theorem fits_single (x : Local (p+2)) (h : x.2 < b) : Fits b (single (K := K) x) := by
  intro i
  unfold single
  split
  · exact short_unit h
  · exact short_zero _

def source (a b c r : Nat) (l : Fin 4) (x : Local (p+2)) : Rows K (p+1) :=
  if l = 0 then U r (single x) else lift r p b (c+a) (unitPoly x.2)

theorem fits_source (size : (p+1)*r = b+c+a) (l : Fin 4) (x : Local (p+2))
    (hx : x.2 < sourceLength a b c l) : Fits (b+r) (source (K := K) a b c r l x) := by
  unfold source
  split
  · rename_i h
    exact U_fits _ (fits_single _ (by simpa [sourceLength,h] using hx))
  · exact fits_lift (by omega) _

def slice (a b c r t : Nat) (x y : Local (p+2)) (l j : Fin 4) : K :=
  readout r (b+a) c j y (shiftRows t (source a b c r l x))

theorem slice_zero (size : (p+1)*r = b+c+a) (ht : t ≤ a) (x y : Local (p+2))
    (l j : Fin 4) (hx : x.2 < sourceLength a b c l) (hl : l = 0 ∨ l = 3)
    (hj : j = 0 ∨ j = 3) (lt : l < j) :
    slice a b c r t x y l j = (0:K) := by
  have h := fits_single (K := K) x (b := b) (by simpa [sourceLength,show l = 0 by omega] using hx)
  simp only [slice,source,readout,show l = 0 by omega,show j = 3 by omega,
    ite_true,show (3:Fin 4) ≠ 0 by decide,ite_false,U_shift,Q_U (c := c) (r := r) (by omega) (h.shifted ht),zero_at]

theorem slice_diagonal (size : (p+1)*r = b+c+a) (ht : t ≤ a) (x y : Local (p+2))
    (l : Fin 4) (hx : x.2 < sourceLength a b c l) (hy : y.2 < targetLength a b c l)
    (hl : l = 0 ∨ l = 3) : slice a b c r t x y l l = (child t x y l : K) := by
  rcases hl with rfl|rfl
  · have h := fits_single (K := K) x (b := b) (by simpa [sourceLength] using hx)
    simp only [slice,source,readout,ite_true,U_shift,pull_U (r := r) (by omega) (h.shifted ht)]
    by_cases e : x.1 = y.1
    · simp [shiftRows,single,child,e,shift_unit]
    · simp [shiftRows,single,child,e,Ne.symm e]
  · have cap : y.2 < c := by simpa [targetLength] using hy
    simp [slice,source,readout,Q,lift,combine_shift,combine_merge,middle_shift ht,child,
      transpose,low,drop,unitPoly,cap,eq_comm]

def inputMap (a b c r : Nat) (l : Fin 4) (x : Local (p+2)) (i : Cell p (b+r)) : K :=
  source a b c r l x i.1 i.2.val

def outputMap (a b c r : Nat) (j : Fin 4) (y : Local (p+2)) (i : Cell p (b+r+a)) : K :=
  readout r (b+a) c j y (impulse i)

theorem factor_slice (size : (p+1)*r = b+c+a) (t : Fin (a+1)) (x y : Local (p+2))
    (l j : Fin 4) (hx : x.2 < sourceLength a b c l) :
    total (cells p (b+r)).entries (fun i =>
      total (cells p (b+r+a)).entries (fun o =>
        coefficient t i o * (inputMap a b c r l x i * outputMap a b c r j y o))) =
      slice (K := K) a b c r t.val x y l j := by
  rw [slice,← shifted_sum t _ (fits_source size l x hx),readout_sum]
  apply total_congr
  intro i _
  rw [readout_scale]
  refine Eq.trans ?_ (BatchRestriction.select _ (cells_nd p (b+r+a)) (shifted t i)
    (Schedule.covers _ _) (fun o => inputMap a b c r l x i * outputMap a b c r j y o))
  apply total_congr
  intro o _
  unfold coefficient
  split <;> simp [Semiring.one_mul,Semiring.zero_mul]

def laws (K : Type u) [CommRing K] (size : (p+1)*r = b+c+a) : BinaryBatch.Laws K p a b c r where
  slice := slice a b c r
  inputMap := inputMap a b c r
  outputMap := outputMap a b c r
  lower := fun ht x y l j hx hl hj lt => slice_zero size ht x y l j hx hl hj lt
  diagonal := fun ht x y l hx hy hl => slice_diagonal size ht x y l hx hy hl
  factor := fun t x y l j hx _ _ _ => factor_slice size t x y l j hx

end ThinMatmul.BinarySplit
