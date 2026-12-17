import ThinMatmul.PackedBranchMatrix

/-!
# Three blocks of the parallel-copy tensor

At each child the same parallel index survives on both readers.
An ordinary child also carries the enlarged dot digit. An exchange
child carries no additional digit and the polynomial shift reverses.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.PolynomialSplit ThinMatmul.MultiTensor
open ThinMatmul.ScanCircuit (sumOn)
universe u
variable {K : Type u} [CommRing K] {a m r b c u₀ : Nat}

abbrev Address (u₀ m : Nat) := Fin u₀ × Fin (m+1) × Nat

def oneRow (x : Address u₀ m) : RowsAt K u₀ (m+1) :=
  fun i j k => if x.1 = i ∧ x.2.1 = j ∧ x.2.2 = k then 1 else 0

def onePoly (x : Address u₀ m) : Quotients K u₀ :=
  fun i k => if x.1 = i ∧ x.2.2 = k then 1 else 0

theorem oneRow_fit {x : Address u₀ m} (h : x.2.2 < b) : Bound b (oneRow (K:=K) x) := by
  intro i j k hk
  simp [oneRow,show x.2.2 ≠ k by omega]

theorem onePoly_fit {x : Address u₀ m} (h : x.2.2 < c) : ShortAt c (onePoly (K:=K) x) := by
  intro i k hk
  simp [onePoly,show x.2.2 ≠ k by omega]

def child (t : Nat) (q : Bool) (x y : Address u₀ m) : K :=
  if x.1 = y.1 ∧ (if q then x.2.2 = t+y.2.2 else x.2.1 = y.2.1 ∧ x.2.2+t = y.2.2)
  then 1 else 0

structure Split (K : Type u) [CommRing K] (u₀ m a b c r : Nat) where
  positive : 0 < m
  size : m*r = b+c+a
  lift : Lift K u₀ m r b (c+a)
  decode : Decoder K u₀ m r (b+a)
  linear : DLinear decode

namespace Split
variable (S : Split K u₀ m a b c r)

def put (q : Bool) (x : Address u₀ m) : RowsAt K u₀ m :=
  if q then S.lift.put (onePoly x) else ordinary r (oneRow x)

theorem put_fits (q : Bool) (x : Address u₀ m) (hx : x.2.2 < if q then c+a else b) :
    Bound (b+r) (S.put q x) := by
  cases q with
  | false => exact fun i => BinarySplit.U_fits _ (oneRow_fit hx i)
  | true => exact S.lift.fit _ (onePoly_fit hx)

def get (q : Bool) (y : Address u₀ m) (X : RowsAt K u₀ m) :=
  if q then exchange r (b+a) c X y.1 y.2.2 else S.decode.get X y.1 y.2.1 y.2.2

theorem get_linear (q : Bool) (y : Address u₀ m) : Linear (S.get q y) := by
  intro d X Y
  cases q with
  | false =>
    exact congrFun (congrFun (congrFun (S.linear d X Y) y.1) y.2.1) y.2.2
  | true =>
    exact congrFun (blend_read (r:=r) (b:=b+a) (c:=c) d (X y.1) (Y y.1)) y.2.2

def slice (t : Nat) (q j : Bool) (x y : Address u₀ m) :=
  S.get j y (shiftBy t (S.put q x))

theorem lower {t : Nat} (ht : t ≤ a) (x y : Address u₀ m) (hx : x.2.2 < b) :
    S.slice t false true x y = 0 := by
  change exchange r (b+a) c (shiftBy t (ordinary r (oneRow (K:=K) x))) y.1 y.2.2 = _
  rw [ordinary_shift,zero_corner (r:=r) (c:=c) S.positive (by have := S.size; omega)
    (shiftBy t (oneRow x)) (fun i => (oneRow_fit hx i).shifted ht)]
  rfl

theorem diagonal {t : Nat} (ht : t ≤ a) (q : Bool) (x y : Address u₀ m)
    (hx : x.2.2 < if q then c+a else b) (hy : y.2.2 < if q then c else b+a) :
    S.slice t q q x y = child t q x y := by
  cases q with
  | false =>
    change S.decode.get (shiftBy t (ordinary r (oneRow x))) y.1 y.2.1 y.2.2 = _
    rw [ordinary_shift,S.decode.readback (shiftBy t (oneRow x)) (fun i => (oneRow_fit hx i).shifted ht)]
    simp only [shiftBy,shiftRows,shift,oneRow,child,Bool.false_eq_true,ite_false]
    split <;> (try split) <;> (try split) <;> first | rfl | (exfalso; omega) | grind
  | true =>
    change read r (b+a) c (shiftRows t (S.lift.put (onePoly x) y.1)) y.2.2 = _
    rw [read_shift ht]
    have eq := congrFun (S.lift.readback (onePoly x) (onePoly_fit hx)) y.1
    unfold exchange at eq
    rw [eq,transpose,low,ite_eq_left (show y.2.2 < c from hy)]
    rfl

theorem factor (t : Fin (a+1)) (q j : Bool) (x y : Address u₀ m)
    (hx : x.2.2 < if q then c+a else b) :
    sumOn (cells u₀ m (b+r)) (fun z => sumOn (cells u₀ m (b+r+a)) (fun w =>
      delta (move t z) w * (value (S.put q x) z * S.get j y (unit w)))) =
      S.slice t.val q j x y :=
  contraction t _ (S.put_fits q x hx) (S.get_linear j y)

end Split
end ThinMatmul.PackedBranch.Parallel
