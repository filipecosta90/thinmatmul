import ThinMatmul.PackedBranchLinear
import ThinMatmul.MultiRules

/-!
# Contracting the two parallel reader matrices

A parent coordinate includes the independent split number, the
old dot digit and the monomial. Expand the output functional on
these coordinates to obtain a genuine matrix entry on each leg.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.PolynomialSplit ThinMatmul.MultiTensor
open ThinMatmul.ScanCircuit (sumOn)
open ThinMatmul.PackedDigit (cross cross_nodup)
universe u
variable {K : Type u} [CommRing K] {a n m r b c u₀ : Nat} {J : Type}

abbrev Cell (u₀ m n : Nat) := Fin u₀ × Fin m × Fin n

def cells (u₀ m n : Nat) := cross (List.finRange u₀) (cross (List.finRange m) (List.finRange n))

theorem cells_nd (u₀ m n : Nat) : (cells u₀ m n).Nodup :=
  cross_nodup (List.nodup_finRange _) (cross_nodup (List.nodup_finRange _) (List.nodup_finRange _))

theorem cells_mem (x : Cell u₀ m n) : x ∈ cells u₀ m n :=
  mem_pair (List.mem_finRange _) (mem_pair (List.mem_finRange _) (List.mem_finRange _))

def move (t : Fin (a+1)) (x : Cell u₀ m n) : Cell u₀ m (n+a) :=
  (x.1,x.2.1,⟨x.2.2.val+t.val,by have := x.2.2.isLt; omega⟩)

def value (X : RowsAt K u₀ m) (x : Cell u₀ m n) := X x.1 x.2.1 x.2.2.val

def unit (x : Cell u₀ m n) : RowsAt K u₀ m :=
  fun i j k => if x.1 = i ∧ x.2.1 = j ∧ x.2.2.val = k then 1 else 0

def Linear (f : RowsAt K u₀ m → K) :=
  ∀ (a : K) x y, f (x + scaleAt a y) = f x + a * f y

def expand (l : List J) (w : J → K) (g : J → RowsAt K u₀ m) : RowsAt K u₀ m :=
  fun i j k => sumOn l (fun x => w x * g x i j k)

theorem Linear.expand_eq {f : RowsAt K u₀ m → K} (hf : Linear f)
    (l : List J) (w : J → K) (g : J → RowsAt K u₀ m) :
    f (expand l w g) = sumOn l (fun x => w x * f (g x)) := by
  induction l with
  | nil =>
    have e := hf 1 0 0
    have z : scaleAt (1:K) (0 : RowsAt K u₀ m) = 0 := by
      funext i j k
      exact Semiring.one_mul _
    rw [z,AddCommMonoid.add_zero,Semiring.one_mul] at e
    change f 0 = 0
    grind
  | cons x l ih =>
    have e : expand (x::l) w g = expand l w g + scaleAt (w x) (g x) := by
      funext i j k
      exact AddCommMonoid.add_comm _ _
    rw [e,hf,ih]
    exact AddCommMonoid.add_comm _ _

theorem shifted (t : Fin (a+1)) (X : RowsAt K u₀ m) (fit : Bound n X) :
    expand (cells u₀ m n) (value X) (fun x => unit (move t x)) = shiftBy t.val X := by
  funext i j k
  change sumOn (cells u₀ m n) (fun x => value X x *
    (if x.1 = i ∧ x.2.1 = j ∧ x.2.2.val+t.val=k then 1 else 0)) = shift t.val (X i j) k
  by_cases ok : t.val ≤ k ∧ k-t.val < n
  · let y : Cell u₀ m n := (i,j,⟨k-t.val,ok.2⟩)
    rw [shift,ite_eq_left ok.1]
    refine Eq.trans ?_ (pick _ (cells_nd ..) y (cells_mem y) (value X))
    apply congr_sum
    intro x _
    have hit : (x.1 = i ∧ x.2.1 = j ∧ x.2.2.val+t.val=k) ↔ y = x := by
      simp only [y,Prod.ext_iff,Fin.ext_iff]
      omega
    by_cases h : y = x <;>
      simp [hit,h,delta,Semiring.one_mul,Semiring.mul_one,Semiring.mul_zero,Semiring.zero_mul]
  · have z : shift t.val (X i j) k = 0 := by
      unfold shift
      split
      · exact fit i j _ (by omega)
      · rfl
    rw [z]
    refine Eq.trans ?_ (ScanCircuit.sumOn_zero (cells u₀ m n))
    apply congr_sum
    intro x _
    have h : ¬ (x.1 = i ∧ x.2.1 = j ∧ x.2.2.val+t.val=k) := by have := x.2.2.isLt; omega
    rw [ite_eq_right h,Semiring.mul_zero]

theorem contraction (t : Fin (a+1)) (X : RowsAt K u₀ m) (fit : Bound n X)
    {f : RowsAt K u₀ m → K} (hf : Linear f) :
    sumOn (cells u₀ m n) (fun x => sumOn (cells u₀ m (n+a)) (fun y =>
      delta (move t x) y * (value X x * f (unit y)))) = f (shiftBy t.val X) := by
  rw [← shifted t X fit,hf.expand_eq]
  apply congr_sum
  intro x _
  exact pick _ (cells_nd ..) (move t x) (cells_mem _) (fun y => value X x * f (unit y))

end ThinMatmul.PackedBranch.Parallel
