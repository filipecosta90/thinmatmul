import WindowRecordSite

/-! Recover the actual routed ports by Euclidean division. There is no
scan through the live Cartesian product, or either returning product.
Only the class of one small copy must be determined. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5800
namespace ThinMatmul.IntegralAlgebra.Recover.Radix
open PackedBranch (Job)
open PackedBranch.Parallel (Method Mark capacity cash reserve digits marks identify)
open PackedDigit (cross cross_length)
open ReaderSwap (allCopies p Copy rounded width next)
open LiveCap.Inventory (combine live spent)
open VectorBranch.Routed (Old New)
attribute [local instance high] wired
variable {m a b n u v : ℕ} {hm : 0 < m} {j : Job} {X Y : Type}

def split (i : Fin (u*v)) := (combine (b:=u) (c:=v)).symm i

theorem split_eq (i : Fin (u*v)) :
    (split i).1.val = i.val/v ∧ (split i).2.val = i.val%v := ⟨rfl,rfl⟩

theorem point (xs : List X) (ys : List Y) (_hx : xs.length = u) (hy : ys.length = v)
    (i : Fin (u*v)) (li : i.val < (cross xs ys).length)
    (h₁ : (split i).1.val < xs.length) (h₂ : (split i).2.val < ys.length) :
    (cross xs ys)[i.val] = (xs[(split i).1.val],ys[(split i).2.val]) := by
  have back : (split i).1.val*ys.length + (split i).2.val = i.val := by
    rw [hy]
    exact congrArg Fin.val (combine.apply_symm_apply i)
  have e := MultiTerminal.cross_get xs ys h₁ h₂ (back.symm ▸ li)
  simpa only [back] using e

theorem square (i : Fin (u*v))
    (li : i.val < (cross (List.finRange u) (List.finRange v)).length) :
    (cross (List.finRange u) (List.finRange v))[i.val] = split i := by
  rw [point _ _ List.length_finRange List.length_finRange i li
    (by simp) (by simp)]
  ext <;> simp

def oldPort (z : Method (K hm) j) (w L : ℕ) (i : Fin (L*capacity z.second z.n w)) :
    Old z.second z.n w L :=
  let x := split i
  let y := split (u:=(z.n+1)*p z.second z.n) (v:=w) x.2
  (x.1,identify z.pos (split y.1),y.2)

theorem live_at (z : Method (K hm) j) (w : ℕ) (i : Fin (capacity z.second z.n w)) :
    (live z w).symm i =
      (identify z.pos (split (split (u:=(z.n+1)*p z.second z.n) (v:=w) i).1),
        (split (u:=(z.n+1)*p z.second z.n) (v:=w) i).2) := by
  have len : (PackedBranch.Parallel.digits z.second z.pos).length = (z.n+1)*p z.second z.n :=
    by simp [PackedBranch.Parallel.digits,allCopies,cross_length]
  have lim : i.val < (reserve z.second z.pos w).length := by
    rw [PackedBranch.Parallel.reserve_len]
    exact i.isLt
  change (reserve z.second z.pos w)[i.val] = _
  unfold capacity at i
  refine (point _ _ len List.length_finRange i lim (by rw [len]; exact Fin.isLt _) (by simp)).trans ?_
  unfold PackedBranch.Parallel.digits allCopies
  rw [List.getElem_map,square,List.getElem_finRange]
  rfl

theorem oldPort_eq (z : Method (K hm) j) (w L : ℕ) (i : Fin (L*capacity z.second z.n w)) :
    oldPort z w L i = (Recover.before z w L).symm i := by
  change _ = ((split i).1,(live z w).symm (split i).2)
  rw [live_at]
  rfl

theorem stage (z : Method (K hm) j) (q : Bool) (w : ℕ) :
    cash z.second q z.n w = width z.second q z.n * next z.second q z.n (rounded z.second z.n w) := by
  exact (ReaderSwap.proportion (ReaderSwap.ready_rounded z.second z.n w q)).symm

def markPort (z : Method (K hm) j) (q : Bool) (w : ℕ) (i : Fin (cash z.second q z.n w)) :
    Mark z.second q z.n (rounded z.second z.n w) :=
  split (Fin.cast (stage z q w) i)

theorem markPort_eq (z : Method (K hm) j) (q : Bool) (w : ℕ) (i : Fin (cash z.second q z.n w)) :
    markPort z q w i = (spent z q w).symm i := by
  have lt : (Fin.cast (stage z q w) i).val < (marks z.second q z.n (rounded z.second z.n w)).length := by
    rw [PackedBranch.Parallel.marks_count (ReaderSwap.ready_rounded z.second z.n w)]
    exact i.isLt
  exact (square (Fin.cast (stage z q w) i) lt).symm

def newPort (z : Method (K hm) j) (w : ℕ) (L : Bool → ℕ)
    (i : Fin (L false * cash z.second false z.n w + L true * cash z.second true z.n w)) :
    New z.second z.n w L :=
  match finSumFinEquiv.symm i with
  | .inl x => ⟨false,(split x).1,markPort z false w (split x).2⟩
  | .inr x => ⟨true,(split x).1,markPort z true w (split x).2⟩

theorem newPort_eq (z : Method (K hm) j) (w : ℕ) (L : Bool → ℕ)
    (i : Fin (L false * cash z.second false z.n w + L true * cash z.second true z.n w)) :
    newPort z w L i = (Recover.after z w L).symm i := by
  let g (q : Bool) (x : Fin (L q * cash z.second q z.n w)) : New z.second z.n w L :=
    ⟨q,(split x).1,(spent z q w).symm (split x).2⟩
  change newPort z w L i = Sum.elim (g false) (g true) (finSumFinEquiv.symm i)
  unfold newPort
  cases finSumFinEquiv.symm i <;> simp [g,markPort_eq]

end ThinMatmul.IntegralAlgebra.Recover.Radix
