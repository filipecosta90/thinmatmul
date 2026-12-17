import ThinMatmul.ReaderSwapTranspose

/-!
# Two classes of copy coordinates

Here u = n+1. The Boolean second distinguishes the two moves.
Only the last row of the second move lacks a pivot. Every added
direction in that move has a negative entry one row lower and one
column earlier. All quotient rows are in increasing degree order.
-/

namespace ThinMatmul.ReaderSwap
open Lean.Grind ThinMatmul.Panel
universe u
variable {K : Type u} [CommRing K] {n : Nat} {second : Bool}

abbrev a1 (second : Bool) (n : Nat) := if second then n else n+1
def p (second : Bool) (n : Nat) := n + a1 second n
def a0 (second : Bool) (n : Nat) := (p second n + 1)*n

theorem sizes (second : Bool) (n : Nat) :
    a0 second n + a1 second n = p second n * (n+1) := by
  unfold a0 p
  grind

theorem moves (n : Nat) :
    p false n = 2*(n+1)-1 ∧ p true n = 2*(n+1)-2 := by
  simp [p,a1]
  omega

theorem apart (hn : 0 < n) : n < p second n := by
  unfold p a1
  split <;> omega

theorem rows (second : Bool) (n : Nat) : a1 second n ≤ n+1 := by
  unfold a1
  split <;> omega

abbrev Copy (second : Bool) (n : Nat) := Grid (n+1) (p second n)
abbrev Array (K : Type u) (second : Bool) (n : Nat) := Copy second n → Fin (n+1) → K
abbrev Exchange (K : Type u) (second : Bool) (n : Nat) := Grid (a1 second n) (n+1) → K
abbrev QuotientRows (K : Type u) (second : Bool) (n : Nat) := Grid (n+1) (a1 second n) → K

def pivot (hn : 0 < n) (i : Fin (a1 second n)) : Copy second n :=
  (Fin.castLE (rows second n) i,⟨n,apart hn⟩)

def low (hn : 0 < n) (i : Fin n) : Copy true n :=
  (i.succ,⟨n-1,Nat.lt_trans (by omega) (apart hn)⟩)

def atPivot (hn : 0 < n) (v : Array K second n) : Exchange K second n :=
  fun z => v (pivot hn z.1) z.2

/-- Coordinates of the directions loaded with arbitrary polynomials. -/
def directions (x : Exchange K second n) : Array K second n := fun z k =>
  (if z.2.val = n then read x z.1.val k.val else 0) -
  (if second ∧ z.2.val+1 = n ∧ 0 < z.1.val then read x (z.1.val-1) k.val else 0)

theorem pivots (hn : 0 < n) (x : Exchange K second n) : atPivot hn (directions x) = x := by
  funext z
  simp only [atPivot,directions,pivot,Fin.val_castLE]
  rw [inside x _ _ z.1.isLt z.2.isLt]
  grind

theorem lows (hn : 0 < n) (x : Exchange K true n) (i : Fin n) (k : Fin (n+1)) :
    directions x (low hn i) k = -x (i,k) := by
  simp only [directions,low,Fin.val_succ,Nat.succ_sub_one]
  rw [inside x _ _ i.isLt k.isLt]
  grind

theorem supported (hn : 0 < n) (x : Exchange K second n)
    (z : Copy second n) (k : Fin (n+1)) (h : directions x z k ≠ 0) :
    (∃ i, pivot hn i = z) ∨ (second ∧ z.2.val+1 = n ∧ 0 < z.1.val) := by
  by_cases s : second ∧ z.2.val+1 = n ∧ 0 < z.1.val
  · exact Or.inr s
  left
  unfold directions at h
  rw [ite_eq_right s] at h
  by_cases e : z.2.val = n
  · by_cases i : z.1.val < a1 second n
    · exact ⟨⟨_,i⟩,Prod.ext (Fin.ext rfl) (Fin.ext e.symm)⟩
    · rw [absent _ _ _ (by omega)] at h
      grind
  · grind

/-- Shift the jth polynomial by j, then read coefficient n+k. -/
def shifted (v : Array K second n) (i : Fin (n+1)) (k : Fin (a1 second n))
    (j : Fin (p second n)) : K :=
  if j.val ≤ n+k.val then
    if e : n+k.val-j.val < n+1 then v (i,j) ⟨_,e⟩ else 0
  else 0

def quotient (v : Array K second n) : QuotientRows K second n :=
  fun z => total (List.finRange (p second n)) (shifted v z.1 z.2)

theorem quotient_sub (x y : Array K second n) :
    quotient (fun z k => x z k - y z k) = fun t => quotient x t - quotient y t := by
  funext t
  rw [quotient,quotient,quotient,← total_sub]
  apply total_congr
  intro j _
  unfold shifted
  split <;> first | split <;> grind | grind

theorem shifted_first (x : Exchange K false n) (i k : Fin (n+1))
    (j : Fin (p false n)) :
    shifted (second := false) (directions x) i k j =
      if j.val = n then x (i,k) else 0 := by
  unfold shifted directions
  by_cases e : j.val = n
  · have a : n+k.val-j.val = k.val := by omega
    simp [e,show k.val < n+1 from k.isLt,inside x _ _ i.isLt k.isLt]
    grind
  · simp [e]
    grind

theorem shifted_second (x : Exchange K true n) (i : Fin (n+1)) (k : Fin n)
    (j : Fin (p true n)) :
    shifted (second := true) (directions x) i k j =
      (if j.val = n then read x i.val k.val else 0) -
      (if j.val+1 = n then prev x i.val k.val else 0) := by
  have e₁ : j.val=n → n+k.val-j.val = k.val := by omega
  have e₂ : j.val+1=n → n+k.val-j.val = k.val+1 := by omega
  unfold shifted directions prev
  simp only [a1] at *
  grind

theorem delta_nat {a : Nat} {k : Nat} (hk : k < a) (x : K) :
    total (List.finRange a) (fun i => if i.val = k then x else 0) = x := by
  refine Eq.trans ?_ ((total_delta _ (List.nodup_finRange a) ⟨k,hk⟩ x).trans
    (ite_eq_left (List.mem_finRange _)))
  apply total_congr
  intro i _
  simp [Fin.ext_iff,eq_comm]

theorem quotient_first (hn : 0 < n) (x : Exchange K false n) :
    quotient (directions x) = x := by
  funext t
  rw [quotient]
  refine Eq.trans ?_ (delta_nat (apart (second := false) hn) (x t))
  exact total_congr _ fun _ _ => shifted_first x t.1 t.2 _

theorem quotient_second (hn : 0 < n) (x : Exchange K true n) :
    quotient (directions x) = transpose x := by
  funext t
  have h := apart (second := true) hn
  rw [quotient]
  have e (j : Fin (p true n)) : j.val+1 = n ↔ j.val = n-1 := by omega
  change total _ (shifted (second := true) (directions x) t.1 t.2) =
    read x t.1.val t.2.val - prev x t.1.val t.2.val
  have eq (j : Fin (p true n)) := shifted_second x t.1 t.2 j
  simp only [e] at eq
  refine Eq.trans (total_congr _ fun j _ => eq j) ?_
  rw [total_sub,delta_nat h,delta_nat (show n-1 < p true n by omega)]

end ThinMatmul.ReaderSwap
