import ThinMatmul.PackedBranchLabels
import ThinMatmul.ReaderResidueOff

/-!
# Local coefficients of routed columns

Fix the fine residue and the repetition. Each returned position is
an ordinary pair of indices or an exchange index. On a first move
the input column is the polynomial synthesis. On a second move we
read the inverse through the output basis.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.ReaderSwap (p a1 Digit Ready Copy coordinate)
open ThinMatmul.ReaderResidue (pos pos_lt)
universe u
variable {K : Type u} [CommRing K] {h n w a b c v L : Nat} {s q : Bool}

def atDegree (r : Fin h) (k : Fin n) : Fin (n*h) := ⟨pos r k.val,(pos_lt ..).mpr k.isLt⟩

def here (e : L = (n+1)*h) (r : Fin h) (k : Fin (n+1)) : Fin L :=
  Fin.cast e.symm (atDegree r k)

theorem compare_pos (r : Fin h) (i j : Nat) : pos r i = pos r j ↔ i = j := by
  simp only [pos,Nat.add_right_inj]
  exact ⟨fun e => Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt r.isLt) e,congrArg _⟩

def returnedAt (hn : 0 < n) (ready : Ready s n v) (q : Bool)
    (j : Fin v) (i : Fin (n+1)) (l : Fin (ReaderSwap.mult s q n)) (k : Fin L) :
    Fin L × Mark s q n v := (k,receive hn ready q (i,l,j))

theorem posted_at (hn : 0 < n) (ready : Ready s n v) (q : Bool)
    (j : Fin v) (i : Fin (n+1)) (l : Fin (ReaderSwap.mult s q n)) (k : Fin L) :
    posted ready q (returnedAt hn ready q j i l k) =
    ((i,Fin.castLE (mult_le s q n) l,k.val),j) := by
  simp only [returnedAt,posted,send_receive]

private theorem delta_self (j : Fin v) : (delta j j : K) = 1 := by simp [delta]

theorem first_at (hn : 0 < n) (hh : 0 < h) (size : c+a = a1 false n*h)
    (ready : Ready false n v) (crop : v ≤ w) (q : Bool) (j : Fin v) (i : Fin (n+1))
    (l : Fin (ReaderSwap.mult false q n)) (k : Fin (if q then c+a else n*h))
    (t : Fin (n*h+h)) (y : Copy false n) :
    (((firstMove K hn hh size).wired hn ready crop).step q).maps.right
        (returnedAt hn ready q j i l k) (t,unrouted hn ready crop (y,j)) =
      value ((firstMove K hn hh size).put q (i,Fin.castLE (mult_le false q n) l,k.val))
        (y.1,y.2,t) := by
  rw [Split.wired_right,posted_at,column_at]
  simp only [classInput,delta_self,Semiring.mul_one]
  exact back_pick (fun e => value ((firstMove K hn hh size).put q
    (i,Fin.castLE (mult_le false q n) l,k.val)) (e.1,e.2,t)) y

theorem second_at (hn : 0 < n) (hh : 0 < h) (size : b+a = n*h)
    (ready : Ready true n v) (crop : v ≤ w) (q : Bool) (j : Fin v) (i : Fin (n+1))
    (l : Fin (ReaderSwap.mult true q n)) (k : Fin (if q then a1 true n*h else b+a))
    (t : Fin (b+h+a)) (y : Copy true n) :
    (((secondMove K hn hh size).wired hn ready crop).step q).maps.out
        (returnedAt hn ready q j i l k) (t,unrouted hn ready crop (y,j)) =
      classOutput hn (s:=true) (fun e => (secondMove K hn hh size).get q
        (i,Fin.castLE (mult_le true q n) l,k.val) (unit (e.1,e.2,t))) y := by
  rw [Split.wired_out,posted_at,column_at]
  simp only [delta_self,Semiring.mul_one]
  exact output_apply hn _ y

end ThinMatmul.PackedBranch.Parallel
