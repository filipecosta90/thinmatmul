import ThinMatmul.PackedBranchLocal

/-!
# The actual lower off-diagonal block

At one residue the ordinary child coordinate and the local degree
form one class index. Reading a pivot row of the restriction gives
exactly the corresponding entry of the window's lower correction.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.ReaderSwap (p a1 Ready Copy pivot)
open ThinMatmul.ReaderResidue (pos samples sample samples_U ordinaryInput lowerOff Local)
open ThinMatmul.Copies (combine major minor)
universe u
variable {K : Type u} [CommRing K] {h n w a c v : Nat}

theorem combine_same {m : Nat} (i j : Fin m) (a b : Fin n) :
    combine i a = combine j b ↔ i = j ∧ a = b := by
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  constructor
  · intro e
    exact ⟨by simpa using congrArg (major hn) e,by simpa using congrArg (minor hn) e⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem ordinary_sample (K : Type u) [CommRing K] (r : Fin h)
    (i : Fin (n+1)) (l : Fin (p false n+1)) (k : Fin n) (y : Fin (n+1)) :
    samples r (oneRow (K:=K) (i,l,pos r k.val) y) =
    (ordinaryInput (n:=n) (delta (combine l k,i))).val y := by
  funext t b
  simp only [ordinaryInput,samples,sample,oneRow,compare_pos]
  by_cases hit : b < n
  · rw [dite_eq_left hit]
    change (if i = y ∧ l = t ∧ k.val = b then (1:K) else 0) =
      delta (I:=Fin ((p false n+1)*n) × Fin (n+1)) (combine l k,i) (combine t ⟨b,hit⟩,y)
    simp only [delta,Prod.mk.injEq,combine_same]
    simp only [Fin.ext_iff]
    grind
  · rw [dite_eq_right hit,ite_eq_right (by have := k.isLt; omega)]

theorem ordinary_column (hn : 0 < n) (hh : 0 < h) (size : c+a = a1 false n*h)
    (ready : Ready false n v) (crop : v ≤ w) (j : Fin v) (r : Fin h)
    (i : Fin (n+1)) (l : Fin (p false n+1)) (k : Fin n)
    (t : Fin (n+1)) (y : Copy false n) :
    (((firstMove K hn hh size).wired hn ready crop).step false).maps.right
        (returnedAt hn ready false j i l (atDegree r k))
        (here (Nat.succ_mul n h).symm r t,unrouted hn ready crop (y,j)) =
    ReaderSwap.synthesis (ordinaryInput (n:=n) (delta (combine l k,i))).val y t := by
  refine (first_at (K:=K) hn hh size ready crop false j i l (atDegree r k)
    (here (Nat.succ_mul n h).symm r t) y).trans ?_
  change sample r (BinarySplit.U h (oneRow (K:=K) (i,l,pos r k.val) y.1) y.2) t.val = _
  have e := samples_U r (oneRow (K:=K) (i,l,pos r k.val) y.1)
  rw [ordinary_sample] at e
  exact congrFun (congrFun e y.2) t.val

theorem lower_spill (hn : 0 < n) (hh : 0 < h) (size : c+a = a1 false n*h)
    (ready : Ready false n v) (crop : v ≤ w) (j : Fin v) (r : Fin h)
    (x : Local false false n) (z : Local false true n) :
    (((firstMove K hn hh size).wired hn ready crop).step false).maps.right
        (returnedAt hn ready false j x.2 (major hn x.1) (atDegree r (minor hn x.1)))
        (here (Nat.succ_mul n h).symm r z.2,unrouted hn ready crop (pivot hn z.1,j)) =
    lowerOff hn (delta x) z := by
  have e := ordinary_column (K:=K) hn hh size ready crop j r x.2 (major hn x.1)
    (minor hn x.1) z.2 (pivot hn z.1)
  refine e.trans (congrArg (fun u : Local false false n => lowerOff hn (delta u) z) ?_)
  exact Prod.ext (Copies.join_split hn x.1) rfl

end ThinMatmul.PackedBranch.Parallel
