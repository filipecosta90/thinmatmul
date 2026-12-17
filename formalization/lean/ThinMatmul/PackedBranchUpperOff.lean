import ThinMatmul.PackedBranchLowerOff

/-!
# The actual upper off-diagonal block

An exchange column on the second move reads a reversed quotient.
After the paired basis changes, evaluation at an ordinary row is
precisely the inverse-transpose correction in the window.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.ReaderSwap (p a1 Ready Copy pivot ordinary_ne_pivot)
open ThinMatmul.ReaderResidue (pos samples sample Local ordinaryUnit upperOff exchangeFunctional)
universe u
variable {K : Type u} [CommRing K] {h n w a b v L : Nat}

theorem exchange_pick (x : Local true true n) (y : ReaderSwap.QuotientRows K true n) :
    exchangeFunctional (delta x) y = y (x.2,x.1.rev) := by
  change Fin n × Fin (n+1) at x
  change ScanCircuit.sumOn (List.finRange n) (fun i =>
    ScanCircuit.sumOn (List.finRange (n+1)) (fun j =>
      delta (I:=Fin n × Fin (n+1)) x (i,j) * y (j,i.rev))) = _
  refine Eq.trans ?_ (pick _ (List.nodup_finRange _) x.1 (List.mem_finRange _)
    (fun i => y (x.2,i.rev)))
  apply congr_sum
  intro i _
  refine Eq.trans ?_ (pick _ (List.nodup_finRange _) x.2 (List.mem_finRange _)
    (fun j => delta x.1 i * y (j,i.rev)))
  apply congr_sum
  intro j _
  rw [MultiTensor.Rank.delta_pair]
  grind

theorem gather_basis (K : Type u) [CommRing K] (e : L = (n+1)*h) (r : Fin h)
    (t : Fin (n+1)) (y : Copy true n) :
    gather true r (unit (K:=K) (y.1,y.2,here e r t)) =
      fun z k => if z = y ∧ k = t then 1 else 0 := by
  funext z k
  simp only [gather,unit,here,Fin.val_cast,atDegree,compare_pos,Prod.ext_iff,Fin.ext_iff]
  grind

theorem basis_short (e : L = (n+1)*h) (r : Fin h) (t : Fin (n+1)) (y : Copy true n) :
    Bound (n*h+h) (unit (K:=K) (y.1,y.2,here e r t)) := by
  intro i j k hk
  have ne : (here e r t).val ≠ k := by
    have := (here e r t).isLt
    rw [Nat.succ_mul] at e
    omega
  simp [unit,ne]

theorem class_ordinary (hn : 0 < n) (W : Copy true n → K)
    (z : Fin (ReaderSwap.a0 true n)) :
    classOutput hn W (ReaderSwap.ordinary hn z) = W (ReaderSwap.ordinary hn z) := by
  simp only [classOutput]
  rw [ReaderSwap.transport_off _ _ _ _ (fun i => Ne.symm (ordinary_ne_pivot hn z i))]
  grind

theorem upper_spill (hn : 0 < n) (hh : 0 < h) (size : b+a = n*h)
    (ready : Ready true n v) (crop : v ≤ w) (j : Fin v) (r : Fin h)
    (x : Local true true n) (z : Local true false n) :
    let e : b+h+a = (n+1)*h := by rw [Nat.succ_mul,← size]; omega
    (((secondMove K hn hh size).wired hn ready crop).step true).maps.out
        (returnedAt hn ready true j x.2 (0 : Fin 1) (atDegree r.rev x.1))
        (here e r z.2,unrouted hn ready crop (ReaderSwap.ordinary hn z.1,j)) =
    upperOff hn (delta x) z := by
  intro e
  let y := ReaderSwap.ordinary (second:=true) hn z.1
  refine (second_at (K:=K) hn hh size ready crop true j x.2 (0 : Fin 1)
    (atDegree r.rev x.1) (here e r z.2) y).trans ?_
  refine (class_ordinary hn _ z.1).trans ?_
  let X : RowsAt K (n+1) (p true n) := unit (y.1,y.2,here e r z.2)
  change exchange h (b+a) (a1 true n*h) X x.2 (pos r.rev x.1.val) =
    exchangeFunctional (delta x) (ReaderSwap.quotient
      (ReaderSwap.pack (ordinaryUnit K hn z).1.val (ordinaryUnit K hn z).2))
  rw [size,exchange_pick]
  have pck : ReaderSwap.pack (ordinaryUnit K hn z).1.val (ordinaryUnit K hn z).2 =
      gather true r X := by
    rw [show gather true r X = _ from gather_basis K e r z.2 y]
    funext u k
    simp only [ReaderSwap.pack,ordinaryUnit,ReaderSwap.directions,ReaderSwap.read,y]
    grind
  rw [pck,read_gather hn X (basis_short e r z.2 y)]
  change Fin n × Fin (n+1) at x
  exact congrArg (fun u : Fin n => exchange h (n*h) (a1 true n*h) X x.2 (pos r.rev u.val))
    (Fin.rev_rev x.1).symm

end ThinMatmul.PackedBranch.Parallel
