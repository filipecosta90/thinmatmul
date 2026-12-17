import ThinMatmul.ReaderSwapTriangular
import ThinMatmul.ReaderResidueLabels

/-!
# Changing the lift on a parallel family of binary splits

A lift can mix the parallel copies. So can the ordinary readout.
On every held monomial, the ordinary diagonal, the zero corner and
the exchanged diagonal remain unchanged. The unused fourth block
need not agree with the monomial construction. These statements
use the unsplit polynomial lengths and are valid over a ring.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.PolynomialSplit ThinMatmul.BinarySplit
universe u
variable {K : Type u} [CommRing K] {u₀ m a b c r t : Nat}

abbrev RowsAt (K : Type u) (u₀ m : Nat) := Fin u₀ → Rows K m
abbrev Quotients (K : Type u) (u₀ : Nat) := Fin u₀ → Poly K

def read (r b c : Nat) : {m : Nat} → Rows K m → Poly K
  | 0,_ => 0
  | _+1,x => Q r b c x

def ordinary (r : Nat) (x : RowsAt K u₀ (m+1)) : RowsAt K u₀ m :=
  fun i => U r (x i)

def shiftBy (t : Nat) (x : RowsAt K u₀ m) : RowsAt K u₀ m :=
  fun i => shiftRows t (x i)

def exchange (r b c : Nat) (x : RowsAt K u₀ m) : Quotients K u₀ :=
  fun i => read r b c (x i)

def Bound (b : Nat) (x : RowsAt K u₀ m) := ∀ i, PolynomialSplit.Fits b (x i)
def ShortAt (c : Nat) (z : Quotients K u₀) := ∀ i, Short c (z i)

structure Lift (K : Type u) [CommRing K] (u₀ m r b c : Nat) where
  put : Quotients K u₀ → RowsAt K u₀ m
  fit : ∀ z, ShortAt c z → Bound (b+r) (put z)
  readback : ∀ z, ShortAt c z → exchange r b c (put z) = z

structure Decoder (K : Type u) [CommRing K] (u₀ m r b : Nat) where
  get : RowsAt K u₀ m → RowsAt K u₀ (m+1)
  readback : ∀ f, Bound b f → get (ordinary r f) = f

def plainLift (K : Type u) [CommRing K] (u₀ : Nat) (size : (m+1)*r = b+c) :
    Lift K u₀ (m+1) r b c where
  put z i := lift r m b c (z i)
  fit z _ i := fits_lift size (z i)
  readback _ h := funext fun i => Q_lift r m b (h i)

def plainDecoder (K : Type u) [CommRing K] (u₀ : Nat) (fit : b ≤ (m+1)*r) :
    Decoder K u₀ (m+1) r b where
  get x i := pull r (x i)
  readback _ h := funext fun i => pull_U fit (h i)

theorem read_shift (ht : t ≤ a) (x : Rows K m) :
    read r (b+a) c (shiftRows t x) =
      transpose c t (read r b (c+a) x) := by
  cases m with
  | zero => simp [read,transpose]
  | succ m =>
    funext i
    rw [read,Q,combine_shift]
    simp only [transpose,low,drop,read,Q,middle]
    by_cases hi : i < c
    · rw [ite_eq_left hi,ite_eq_left hi,ite_eq_left (by omega),shift,ite_eq_left (by omega),
        show b+a+c-1-i-t = b+(c+a)-1-(t+i) by omega]
    · simp [hi]

theorem ordinary_shift (t r : Nat) (f : RowsAt K u₀ (m+1)) :
    shiftBy t (ordinary r f) = ordinary r (shiftBy t f) :=
  funext fun _ => U_shift ..

theorem zero_corner (hm : 0 < m) (size : m*r = b+c)
    (f : RowsAt K u₀ (m+1)) (hf : Bound b f) :
    exchange r b c (ordinary r f) = 0 := by
  cases m with
  | zero => omega
  | succ m => exact funext fun i => Q_U size (hf i)

/-- Exactly the three corners used in the binary agreement lemma.
The section and decoder may use different parallel bases. -/
theorem split (hm : 0 < m) (size : m*r = b+c+a) (ht : t ≤ a)
    (L : Lift K u₀ m r b (c+a)) (D : Decoder K u₀ m r (b+a))
    (f : RowsAt K u₀ (m+1)) (hf : Bound b f) (z : Quotients K u₀) (hz : ShortAt (c+a) z) :
    D.get (shiftBy t (ordinary r f)) = shiftBy t f ∧
    exchange r (b+a) c (shiftBy t (ordinary r f)) = 0 ∧
    exchange r (b+a) c (shiftBy t (L.put z)) = fun i => transpose c t (z i) := by
  have hs : Bound (b+a) (shiftBy t f) := fun i => (hf i).shifted ht
  rw [ordinary_shift]
  refine ⟨D.readback _ hs,zero_corner hm (by omega) _ hs,?_⟩
  funext i
  exact (read_shift ht (L.put z i)).trans
    (congrArg (transpose c t) (congrFun (L.readback z hz) i))

end ThinMatmul.PackedBranch.Parallel
