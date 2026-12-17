import ThinMatmul.PackedBranchEntries

/-!
# The column formulas after composition

These formulas expand the actual child-to-parent matrices of the
routed fork, one for each reader. The other reader may use its entire
column while a support argument is run on either leg.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.ReaderSwap
open ThinMatmul.PackedDigit (cross cross_nodup)
open ThinMatmul.ScanCircuit (sumOn)
universe u
variable {K : Type u} [CommRing K] {s : Bool} {n v w a b c r : Nat}
noncomputable section
open scoped Classical
namespace Split
private theorem delta_eq {I : Type} {d e : DecidableEq I} {i j : I} :
    @delta I K _ d i j = @delta I K _ e i j := by rw [Subsingleton.elim d e]


variable (S : Split K (n+1) (p s n) a b c r)
  (hn : 0 < n) (ready : Ready s n v) (crop : v ≤ w)

theorem wired_right (q : Bool) (x : Fin (if q then c+a else b) × Mark s q n v)
    (k : Fin (b+r)) (z : Digit s n × Fin w) :
    ((S.wired hn ready crop).step q).maps.right x (k,z) =
      column hn ready crop (fun i => classInput hn (delta i))
        (value (S.put q (posted ready q x).1)) (posted ready q x).2 k z := by
  refine Eq.trans ?_ (pick _ (cross_nodup (side_nd (n+1) (p s n) (if q then c+a else b) q)
    (List.nodup_finRange v)) (posted ready q x) (posted_mem ..)
    (fun u => column hn ready crop (fun i => classInput hn (delta i))
      (value (S.put q u.1)) u.2 k z))
  apply congr_sum
  intro j _
  congr 1
  · apply delta_eq
  apply congr_sum
  intro h _
  congr 1
  apply congr_sum
  intro g _
  congr 1
  apply delta_eq

theorem wired_out (q : Bool) (x : Fin (if q then c else b+a) × Mark s q n v)
    (k : Fin (b+r+a)) (z : Digit s n × Fin w) :
    ((S.wired hn ready crop).step q).maps.out x (k,z) =
      column hn ready crop (fun i => classOutput hn (delta i))
        (fun t => S.get q (posted ready q x).1 (unit t)) (posted ready q x).2 k z := by
  refine Eq.trans ?_ (pick _ (cross_nodup (side_nd (n+1) (p s n) (if q then c else b+a) q)
    (List.nodup_finRange v)) (posted ready q x) (posted_mem ..)
    (fun u => column hn ready crop (fun i => classOutput hn (delta i))
      (fun t => S.get q u.1 (unit t)) u.2 k z))
  apply congr_sum
  intro j _
  congr 1
  · apply delta_eq
  apply congr_sum
  intro h _
  congr 1
  apply congr_sum
  intro g _
  congr 1
  apply delta_eq

end Split
end
end ThinMatmul.PackedBranch.Parallel
