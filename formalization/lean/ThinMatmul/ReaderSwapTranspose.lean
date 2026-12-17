import ThinMatmul.ReaderSwapInverse

/-! Verification that the two-direction quotient is the transpose
of U for s = p = n and shift 1. -/

namespace ThinMatmul.ReaderSwap
open Lean.Grind ThinMatmul.Panel
universe u
variable {K : Type u} [CommRing K] {n : Nat}

def U (y : Middle K n) : Input K n := fun t =>
  read y t.1.val t.2.val -
    if t.2.val = 0 then 0 else read y (t.1.val+1) (t.2.val-1)

theorem trim_last (f : Nat → K) (h : f n = 0) :
    total (List.finRange (n+1)) (fun i => f i.val) =
    total (List.finRange n) (fun i => f i.val) := by
  rw [total_fin,total_fin,List.range_succ,total_append]
  simp [h,Semiring.add_zero]

theorem trim_first (f : Nat → K) (h : f 0 = 0) :
    total (List.finRange (n+1)) (fun i => f i.val) =
    total (List.finRange n) (fun i => f (i.val+1)) := by
  rw [List.finRange_succ,total_cons,total_map]
  simp only [Fin.val_zero,h,AddCommMonoid.zero_add]
  rfl

theorem transpose_U (x : Input K n) (y : Middle K n) :
    total (List.finRange n) (fun i => total (List.finRange (n+1))
      (fun k => x (i,k) * U y (i,k))) =
    total (List.finRange (n+1)) (fun i => total (List.finRange n)
      (fun k => transpose x (i,k) * y (i,k))) := by
  let a := fun i k => read x i k * read y i k
  let b := fun i k => read x i k * (if k = 0 then 0 else read y (i+1) (k-1))
  let c := fun i k => prev x i k * read y i k
  have lhs (i : Fin n) (k : Fin (n+1)) :
      x (i,k) * U y (i,k) = a i.val k.val - b i.val k.val := by
    unfold a b U
    rw [inside x _ _ i.isLt k.isLt]
    grind
  have rhs (i : Fin (n+1)) (k : Fin n) :
      transpose x (i,k) * y (i,k) = a i.val k.val - c i.val k.val := by
    unfold a c transpose
    rw [inside y _ _ i.isLt k.isLt]
    grind
  have am (i : Fin n) := trim_last (n := n) (a i.val)
    (by simp [a,read,Semiring.mul_zero])
  have bm (i : Fin n) := trim_first (n := n) (b i.val) (by simp [b,Semiring.mul_zero])
  have an := trim_last (n := n)
    (fun i => total (List.finRange n) (fun k => a i k.val)) (by
      simp [a,read,Semiring.zero_mul,total_zero])
  have cn := trim_first (n := n)
    (fun i => total (List.finRange n) (fun k => c i k.val)) (by
      simp [c,prev,Semiring.zero_mul,total_zero])
  simp only [lhs,rhs,total_sub,am,bm,an,cn]
  simp [b,c,prev]

end ThinMatmul.ReaderSwap
