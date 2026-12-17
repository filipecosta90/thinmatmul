import ThinMatmul.PackedBranchClass

/-!
# The routed reader entry either fixes its digit or rises one grade

This statement concerns the actual matrices proving the tensor
restriction. It also asserts that a row outside the rounded part
cannot be used on either move.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.ReaderSwap
universe u
variable {K : Type u} [CommRing K] {h n w a b c : Nat}

theorem first_edge (hn : 0 < n) (hh : 0 < h) (size : c+a = a1 false n*h)
    (q : Bool) (x : Fin (if q then c+a else n*h) × Mark false q n (rounded false n w))
    (k : Fin (n*h+h)) (z : Digit false n × Fin w)
    (nz : (((firstMove K hn hh size).routed hn w).step q).maps.right x (k,z) ≠ 0) :
    Edge false q z x.2 := by
  let ready := ready_rounded false n w
  let crop := (round_loss hn false w).1
  rw [Split.routed,Split.wired_right] at nz
  obtain ⟨i,ok,rep,active⟩ := column_ne hn ready crop _ _ _ _ _ nz
  let d := (ReaderSwap.route hn ready (z.1,i)).1
  refine edge_of_route hn ready crop z x.2 i ok rep ?_
  apply first_class (K:=K) hn hh size q (posted ready q x).1 k d
  exact fun zero => active ((back_pick
    (fun t => value ((firstMove K hn hh size).put q (posted ready q x).1) (t.1,t.2,k))
    (coordinate hn d)).trans zero)

theorem second_edge (hn : 0 < n) (hh : 0 < h) (size : b+a = n*h)
    (q : Bool) (x : Fin (if q then a1 true n*h else b+a) × Mark true q n (rounded true n w))
    (k : Fin (b+h+a)) (z : Digit true n × Fin w)
    (nz : (((secondMove K hn hh size).routed hn w).step q).maps.out x (k,z) ≠ 0) :
    Edge true q z x.2 := by
  let ready := ready_rounded true n w
  let crop := (round_loss hn true w).1
  rw [Split.routed,Split.wired_out] at nz
  obtain ⟨i,ok,rep,active⟩ := column_ne hn ready crop _ _ _ _ _ nz
  let d := (ReaderSwap.route hn ready (z.1,i)).1
  refine edge_of_route hn ready crop z x.2 i ok rep ?_
  apply second_class (K:=K) hn hh size q (posted ready q x).1 k d
  exact fun zero => active ((output_apply hn
    (fun t => (secondMove K hn hh size).get q (posted ready q x).1 (unit (t.1,t.2,k)))
    (coordinate hn d)).trans zero)

end ThinMatmul.PackedBranch.Parallel
