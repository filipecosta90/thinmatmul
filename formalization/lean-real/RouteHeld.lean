import RouteFlow
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ReaderSwap (p Digit rounded)
open PackedHistory (Batch Active Rank)
universe u
variable {K : Type u} [CommRing K] {l n a b c r : Nat} {s : Bool}


open scoped Classical
theorem Split.wired_left (S : Split K (n+1) (p s n) a b c r)
    (hn : 0 < n) (w : Nat) (q : Bool) (i j : Fin (a+1) × Unit) :
    ((S.routed hn w).step q).maps.left i j = delta i j := by
  rcases i with ⟨i,⟨⟩⟩
  rcases j with ⟨j,⟨⟩⟩
  simp only [routed,wired,Fork.post,Fork.prepend,Fork.keep,single,Restriction.keep,Restriction.parallel,
    Restriction.pass,Restriction.thenDo,Maps.comp,Maps.prod,index,pairTensor,
    Tensor.prod,finish,MultiTensor.route,Split.restrict,Split.maps,leaf,root,start,prepare,
    regroup,shuffle,basis,board,tape,pair_sum]
  have ret (x : Fin (a+1)) (f : Fin (a+1) → K) :
      ((List.finRange (a+1)).map (fun y => (if x = y then (1:K) else 0) * f y)).sum = f x := 
    pick _ (List.nodup_finRange _) x (List.mem_finRange _) f
  simp [ScanCircuit.sumOn,delta,Semiring.mul_one,AddCommMonoid.add_zero,ret]

end ThinMatmul.PackedBranch.Parallel
