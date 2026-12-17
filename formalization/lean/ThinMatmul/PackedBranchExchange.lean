import ThinMatmul.PackedBranchOrdinary

/-!
# Exchange diagonal entries in the residue grid

The exchange grid stores the child's residue, reversed from the
parent's. The first matrix reads the direction coefficients. On
the second move, the paired output columns test the quotient of the
corresponding direction as required by the inverse transpose.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.ReaderSwap (p a1 Ready Copy pivot quotient directions)
open ThinMatmul.ReaderResidue (pos samples sample ExGrid exchangeIso)
universe u
variable {K : Type u} [CommRing K] {h n w d a b c v L : Nat} {hd : 0 < d} {t : Fin d}

theorem first_send (hn : 0 < n) (hh : 0 < h) (r : Fin h)
    (x : Address (n+1) (p false n)) (l : Fin (a1 false n)) (k : Fin (n+1)) :
    let y := pivot (second:=false) hn l
    send false hh (onePoly (K:=K) x) y.1 y.2 (pos r k.val) =
      request false (onePoly x) r (l,k) := by
  intro y
  have e := congrFun (congrFun
    (unweave hh (fun t => localLift (request false (onePoly (K:=K) x) t)) r y.1) y.2) k.val
  rw [localLift,ReaderSwap.row,dite_eq_left k.isLt] at e
  exact e.trans (congrFun (ReaderSwap.pivots hn _) (l,k))

theorem exchange_run (K : Type u) [CommRing K] (hn : 0 < n) (div : d ∣ h)
    (x z : ExGrid false n hd h t) :
    (exchangeIso K false hn hd div t).run (delta x) z =
      delta x (z.1,z.2.2,z.2.1.rev) := by
  have e : ReaderResidue.restoreIndex hd div t (ReaderResidue.reverseIndex hd div t z.1) =
      z.1 := Subtype.ext (Fin.rev_rev _)
  exact congrArg (fun u => delta (K:=K) x (u,z.2.2,z.2.1.rev)) e

theorem first_exchange (hn : 0 < n) (hh : 0 < h) (size : c+a = a1 false n*h)
    (ready : Ready false n v) (crop : v ≤ w) (j : Fin v) (div : d ∣ h)
    (x z : ExGrid false n hd h t) (same : x.1 = z.1) :
    (((firstMove K hn hh size).wired hn ready crop).step true).maps.right
        (returnedAt hn ready true j x.2.1 (0 : Fin 1)
          (Fin.cast size.symm (atDegree x.1.val x.2.2)))
        (here (Nat.succ_mul n h).symm z.1.val.rev z.2.1,unrouted hn ready crop
          (pivot hn z.2.2,j)) =
    (exchangeIso K false hn hd div t).run (delta x) z := by
  refine (first_at (K:=K) hn hh size ready crop true j x.2.1 (0 : Fin 1)
    (Fin.cast size.symm (atDegree x.1.val x.2.2))
    (here (Nat.succ_mul n h).symm z.1.val.rev z.2.1) (pivot hn z.2.2)).trans ?_
  rw [first_put,exchange_run]
  refine (first_send (K:=K) hn hh z.1.val.rev
    (x.2.1,Fin.castLE (mult_le false true n) (0 : Fin 1),pos x.1.val x.2.2.val)
    z.2.2 z.2.1).trans ?_
  simp only [request,onePoly,sample,Fin.rev_rev,delta,Prod.ext_iff,same,compare_pos]
  grind

theorem pivot_output (hn : 0 < n) (W : Copy true n → K) (l : Fin n) :
    classOutput hn W (pivot (second:=true) hn l) =
      W (pivot hn l) - W (ReaderSwap.low hn l) := by
  simp only [classOutput]
  rw [ReaderSwap.transport_at (ReaderSwap.low hn) (pivot (second:=true) hn)
    (fun _ _ => ReaderSwap.pivot_inj hn)]

theorem quotient_at (hn : 0 < n) (e : L = (n+1)*h) (r : Fin h)
    (t : Fin (n+1)) (y : Copy true n) (i : Fin (n+1)) (l : Fin n) :
    let X := unit (K:=K) (y.1,y.2,here e r t)
    exchange h (n*h) (a1 true n*h) X i (pos r.rev l.val) =
    quotient (gather true r X) (i,l.rev) := by
  intro X
  rw [read_gather hn X (basis_short e r t y)]
  exact congrArg (fun k : Fin n => exchange h (n*h) (a1 true n*h) X i (pos r.rev k.val))
    (Fin.rev_rev l).symm

theorem second_exchange (hn : 0 < n) (hh : 0 < h) (size : b+a = n*h)
    (ready : Ready true n v) (crop : v ≤ w) (j : Fin v) (div : d ∣ h)
    (x z : ExGrid true n hd h t) (same : x.1 = z.1) :
    let e : b+h+a = (n+1)*h := by rw [Nat.succ_mul,← size]; omega
    (((secondMove K hn hh size).wired hn ready crop).step true).maps.out
        (returnedAt hn ready true j x.2.1 (0 : Fin 1) (atDegree x.1.val x.2.2))
        (here e z.1.val.rev z.2.1,unrouted hn ready crop (pivot hn z.2.2,j)) =
    (exchangeIso K true hn hd div t).undo (delta z) x := by
  intro e
  refine (second_at (K:=K) hn hh size ready crop true j x.2.1 (0 : Fin 1)
    (atDegree x.1.val x.2.2) (here e z.1.val.rev z.2.1) (pivot hn z.2.2)).trans ?_
  refine (pivot_output hn _ z.2.2).trans ?_
  rw [ReaderResidue.exchange_undo,same]
  let r := z.1.val.rev
  let i := z.2.2
  let g := here e r z.2.1
  let X := fun y : Copy true n => unit (K:=K) (y.1,y.2,g)
  let Y := fun y : Copy true n => exchange h (b+a) (a1 true n*h) (X y) x.2.1 (pos z.1.val x.2.2.val)
  have q (y : Copy true n) : Y y = quotient (gather true r (X y)) (x.2.1,x.2.2.rev) := by
    unfold Y
    rw [size]
    have h := quotient_at (K:=K) hn e z.1.val.rev z.2.1 y x.2.1 x.2.2
    simpa only [Fin.rev_rev] using h
  have dir : spike K i r g.val = fun u => delta z (z.1,u.2,u.1) := by
    funext u
    simp only [spike,g,here,Fin.val_cast,atDegree,compare_pos,delta,Prod.ext_iff,i]
    grind
  have id : gather true r (X (pivot hn i)) =
      ReaderSwap.pack (gather true r (X (ReaderSwap.low hn i))) (spike K i r g.val) :=
    spike_value K hn i r g
  change Y (pivot hn i) - Y (ReaderSwap.low hn i) = _
  rw [q,q,id,dir,ReaderSwap.quotient_pack]
  grind

end ThinMatmul.PackedBranch.Parallel
