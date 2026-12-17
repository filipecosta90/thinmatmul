import ThinMatmul.PanelTiles

/-!
# The transposed difference in Appendix F

Put n = u-1. On each diagonal i+k = constant the system is a
path of consecutive differences with a zero boundary value. Start
at the top on the short diagonals and at the bottom on the others.
This gives the integral inverse without a determinant.
-/

namespace ThinMatmul.ReaderSwap
open Lean.Grind
universe u
variable {K : Type u} [CommRing K] {a b n : Nat}

abbrev Grid (a b : Nat) := Fin a × Fin b

def read (x : Grid a b → K) (i j : Nat) : K :=
  if hi : i < a then if hj : j < b then x (⟨i,hi⟩,⟨j,hj⟩) else 0 else 0

theorem inside (x : Grid a b → K) (i j : Nat) (hi : i < a) (hj : j < b) :
    read x i j = x (⟨i,hi⟩,⟨j,hj⟩) := by simp [read,hi,hj]

theorem absent (x : Grid a b → K) (i j : Nat) (h : a ≤ i) : read x i j = 0 := by
  simp [read,Nat.not_lt.mpr h]

abbrev Input (K : Type u) (n : Nat) := Grid n (n+1) → K
abbrev Middle (K : Type u) (n : Nat) := Grid (n+1) n → K

def prev (x : Input K n) (i k : Nat) :=
  if i = 0 then 0 else read x (i-1) (k+1)

def transpose (x : Input K n) : Middle K n := fun u =>
  read x u.1.val u.2.val - prev x u.1.val u.2.val

def forward (y : Middle K n) : Nat → Nat → K
  | 0, _ => 0
  | i+1, k => read y i k + forward y i (k+1)

def backward (y : Middle K n) : Nat → Nat → K
  | 0, _ => 0
  | k+1, i => backward y k (i+1) - read y (i+1) k

def solve (y : Middle K n) (i k : Nat) :=
  if i+k < n then forward y (i+1) k else backward y k i

def inverse (y : Middle K n) : Input K n := fun u => solve y u.1.val u.2.val

theorem boundary (y : Middle K n) (k i : Nat) (h : n ≤ i) : backward y k i = 0 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [backward,ih (i+1) (by omega),absent _ (i+1) k (by omega)]
    grind

theorem read_inverse (y : Middle K n) (i k : Nat) (hk : k ≤ n) :
    read (inverse y) i k = solve y i k := by
  by_cases e : i < n
  · rw [inside _ _ _ e (by omega)]; rfl
  · rw [absent _ _ _ (by omega),solve,ite_eq_right (by omega),boundary _ _ _ (by omega)]

theorem right_inverse (y : Middle K n) : transpose (inverse y) = y := by
  funext u
  rcases u with ⟨⟨i,hi⟩,⟨k,hk⟩⟩
  change read (inverse y) i k - prev (inverse y) i k = _
  rw [read_inverse _ _ _ (by omega),prev]
  cases i with
  | zero =>
    rw [solve,ite_eq_left (by omega),forward,forward,inside _ _ _ hi hk,ite_eq_left rfl]
    grind
  | succ i =>
    rw [ite_eq_right (by omega),Nat.succ_sub_one,read_inverse _ _ _ (by omega)]
    by_cases e : i+1+k < n
    · rw [solve,ite_eq_left e,solve,ite_eq_left (by omega),forward,inside _ _ _ hi hk]
      grind
    · rw [solve,ite_eq_right e,solve,ite_eq_right (by omega),backward,inside _ _ _ hi hk]
      grind

theorem low_side (x : Input K n) (i k : Nat) (h : i+k < n) :
    forward (transpose x) (i+1) k = read x i k := by
  induction i generalizing k with
  | zero =>
    rw [forward,forward,inside _ _ _ (by omega) (by omega)]
    simp [transpose,prev,Semiring.add_zero]
    grind
  | succ i ih =>
    rw [forward,inside _ _ _ (by omega) (by omega),ih _ (by omega)]
    simp only [transpose,prev,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
    grind

theorem high_side (x : Input K n) (k i : Nat) (hk : k ≤ n) (h : n ≤ i+k) :
    backward (transpose x) k i = read x i k := by
  induction k generalizing i with
  | zero => rw [backward,absent _ _ _ (by omega)]
  | succ k ih =>
    by_cases hi : i < n
    · rw [backward,inside (transpose x) _ _ (by omega) (by omega),ih _ (by omega) (by omega)]
      simp only [transpose,prev,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
      grind
    · rw [boundary _ _ _ (by omega),absent _ _ _ (by omega)]

theorem left_inverse (x : Input K n) : inverse (transpose x) = x := by
  funext u
  rcases u with ⟨⟨i,hi⟩,⟨k,hk⟩⟩
  change solve (transpose x) i k = _
  rw [← inside x i k hi hk,solve]
  split
  · exact low_side _ _ _ ‹_›
  · exact high_side _ _ _ (by omega) (by omega)

end ThinMatmul.ReaderSwap
