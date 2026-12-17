import RamLog

/-! The fixed right-hand matrix has a column of ones. In the supplied
monic quotient, its product with a row is exactly the sum of that row.
In particular this computation does not need a choice of field root. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
namespace ThinMatmul.WordRAM.Input
open PackedRam (width width_bounds blocks blocks_bounds)
open Straight (Grid)
open Monic (V digits op)
variable {p r n m g W i j k : ℕ}


abbrev Square (p r n : ℕ) := Grid n n → V p r
abbrev Output (p r n m : ℕ) := Grid n m → V p r

def columns (p n : ℕ) (hr : 0<r) (hm : 0<m) : Grid n m → V p r :=
  fun u => if u.2 = ⟨0,hm⟩ then Pi.single (⟨0,hr⟩ : Fin r) 1 else 0

def answer (Q : List ℕ) (hr : 0<r) (hm : 0<m) (X : Square p r n) : Output p r n m :=
  PackedRam.matrix (bi (op p r Q)) X (columns p n hr hm)

theorem monomial (p : ℕ) (Q : List ℕ) (i : Fin r) (k : ℕ) :
    Monic.vector p r (Monic.powers p r Q k) i.val = Pi.single i 1 := by
  induction k with
  | zero => exact Monic.initial_row i
  | succ k ih =>
    rw [Monic.powers_old Q (show i.val < r+k by omega)]
    exact ih

theorem unit_right (Q : List ℕ) (hr : 0<r) (x : V p r) :
    op p r Q x (Pi.single (⟨0,hr⟩ : Fin r) 1) = x := by
  have h (i : Fin r) : Monic.rows p r Q i ⟨0,hr⟩ = Pi.single i 1 :=
    monomial p Q i r
  funext i
  simp [Monic.op, Pi.single_apply,ite_mul,h,mul_ite]

theorem first (Q : List ℕ) (hr : 0<r) (hm : 0<m) (X : Square p r n) (i : Fin n) :
    answer Q hr hm X (i,⟨0,hm⟩) = ∑ j : Fin n, X (i,j) := by
  change ((List.finRange n).map (fun j => op p r Q (X (i,j))
    (columns p n hr hm (j,⟨0,hm⟩)))).sum = _
  simp [columns,unit_right Q hr,List.finRange,List.sum_ofFn,Function.comp_def]

/-- Row, column, residue coordinate and bit inside the coefficient. -/
structure Position (p r n : ℕ) where
  row : Fin n
  col : Fin n
  coord : Fin r
  bit : Fin (width p)

theorem valid_power (hp : 2≤p) (a : Fin (width p)) : 2^a.val < p := by
  have le : a.val ≤ (p-1).log2 := Nat.le_of_lt_succ a.isLt
  have q := (Nat.pow_le_pow_right (by decide : 0<2) le).trans
    (Nat.log2_self_le (show p-1≠0 by omega))
  omega

def flip (a : Position p r n) : Square p r n :=
  fun ij k => if ij=(a.row,a.col) ∧ k=a.coord then ((2^a.bit.val:ℕ) : ZMod p) else 0

theorem valid_flip (hp : 2≤p) (a : Position p r n) (u : Grid n n) (k : Fin r) :
    (flip a u k).val = if u=(a.row,a.col) ∧ k=a.coord then 2^a.bit.val else 0 := by
  let : NeZero p := ⟨by omega⟩
  unfold flip
  split
  · rw [ZMod.val_natCast,Nat.mod_eq_of_lt (valid_power hp a.bit)]
  · simp

theorem changes (hp : 2≤p) (Q : List ℕ) (hr : 0<r) (hm : 0<m) (a : Position p r n) :
    answer Q hr hm (flip a) (a.row,⟨0,hm⟩) a.coord ≠
      answer Q hr hm (0 : Square p r n) (a.row,⟨0,hm⟩) a.coord := by
  rw [first,first]
  have one : (∑ j : Fin n, flip a (a.row,j)) = flip a (a.row,a.col) := by
    apply Finset.sum_eq_single_of_mem a.col (Finset.mem_univ _)
    intro j _ ne
    funext k
    simp [flip,ne]
  rw [one]
  intro eq
  have b := congrArg ZMod.val eq
  rw [valid_flip hp] at b
  simp at b

end ThinMatmul.WordRAM.Input
