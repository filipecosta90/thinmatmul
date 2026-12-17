import ThinMatmul.PackedBranchRanked

/-!
# Individual entries of the routed restriction

Expose the one surviving repetition after composition of the
restriction matrices. The formula also covers old rows cropped out
by rounding, whose coefficients all vanish.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.ReaderSwap
open ThinMatmul.PackedDigit (cross cross_nodup)
open ThinMatmul.ScanCircuit (sumOn)
universe u
variable {K : Type u} [CommRing K] {s : Bool} {n v w L : Nat}
noncomputable section

def seats (s : Bool) (n v : Nat) := cross (allCopies s n) (List.finRange v)

theorem seats_nd (s : Bool) (n v : Nat) : (seats s n v).Nodup :=
  cross_nodup (all_nodup _ _) (List.nodup_finRange _)

theorem seats_mem (x : Copy s n × Fin v) : x ∈ seats s n v :=
  mem_pair (all_mem _) (List.mem_finRange _)

def lookup (hn : 0 < n) (ready : Ready s n v) (crop : v ≤ w)
    (F : Copy s n → Copy s n → K) (x : Copy s n × Fin v) (z : Digit s n × Fin w) :=
  sumOn (seats s n v) fun j => F x.1 j.1 * delta x.2 j.2 * delta (unrouted hn ready crop j) z

theorem lookup_at (hn : 0 < n) (ready : Ready s n v) (crop : v ≤ w)
    (F : Copy s n → Copy s n → K) (x y : Copy s n × Fin v) :
    lookup hn ready crop F x (unrouted hn ready crop y) = F x.1 y.1 * delta x.2 y.2 := by
  refine Eq.trans ?_ (pick _ (seats_nd s n v) y (seats_mem _)
    (fun j => F x.1 j.1 * delta x.2 j.2))
  apply congr_sum
  intro j _
  have iff : unrouted hn ready crop j = unrouted hn ready crop y ↔ y = j :=
    ⟨fun h => (unrouted_inj hn ready crop h).symm,fun e => congrArg _ e.symm⟩
  simp only [delta,iff]
  exact CommSemiring.mul_comm _ _

theorem lookup_tail (hn : 0 < n) (ready : Ready s n v) (crop : v ≤ w)
    (F : Copy s n → Copy s n → K) (x : Copy s n × Fin v) (z : Digit s n × Fin w)
    (out : v ≤ z.2.val) : lookup hn ready crop F x z = 0 := by
  apply PackedRestriction.vanish
  intro j _
  have ne : unrouted hn ready crop j ≠ z := by
    intro e
    subst z
    exact Nat.not_le_of_gt (Fin.isLt (ReaderSwap.route hn ready (identify hn j.1,j.2)).2) out
  simp [delta,ne,Semiring.mul_zero]

def locate (hn : 0 < n) (ready : Ready s n v) (crop : v ≤ w)
    (F : Copy s n → Copy s n → K) (x : Cell (n+1) (p s n) L × Fin v)
    (k : Fin L) (z : Digit s n × Fin w) :=
  sumOn (cross (List.finRange L) (seats s n v)) fun j =>
    delta (regroupCell (s:=s) x) j * (delta j.1 k * lookup hn ready crop F j.2 z)

theorem locate_at (hn : 0 < n) (ready : Ready s n v) (crop : v ≤ w)
    (F : Copy s n → Copy s n → K) (x : Cell (n+1) (p s n) L × Fin v)
    (k : Fin L) (z : Digit s n × Fin w) :
    locate hn ready crop F x k z =
    delta x.1.2.2 k * lookup hn ready crop F ((x.1.1,x.1.2.1),x.2) z :=
  pick _ (cross_nodup (List.nodup_finRange _) (seats_nd ..))
    (regroupCell (s:=s) x) (regroupCell_mem _) _

def column (hn : 0 < n) (ready : Ready s n v) (crop : v ≤ w)
    (F : Copy s n → Copy s n → K) (W : Cell (n+1) (p s n) L → K)
    (j : Fin v) (k : Fin L) (z : Digit s n × Fin w) :=
  sumOn (cross (cells (n+1) (p s n) L) (List.finRange v)) fun x =>
    W x.1 * delta j x.2 * locate hn ready crop F x k z

theorem column_tail (hn : 0 < n) (ready : Ready s n v) (crop : v ≤ w)
    (F : Copy s n → Copy s n → K) (W : Cell (n+1) (p s n) L → K)
    (j : Fin v) (k : Fin L) (z : Digit s n × Fin w) (out : v ≤ z.2.val) :
    column hn ready crop F W j k z = 0 := by
  apply PackedRestriction.vanish
  intro x _
  rw [locate_at,lookup_tail _ _ _ _ _ _ out,Semiring.mul_zero,Semiring.mul_zero]

theorem column_at (hn : 0 < n) (ready : Ready s n v) (crop : v ≤ w)
    (F : Copy s n → Copy s n → K) (W : Cell (n+1) (p s n) L → K)
    (j : Fin v) (k : Fin L) (y : Copy s n × Fin v) :
    column hn ready crop F W j k (unrouted hn ready crop y) =
    sumOn (allCopies s n) (fun t => W (t.1,t.2,k) * F t y.1) * delta j y.2 := by
  simp only [column,allCopies,cells,pair_sum,locate_at,lookup_at,sum_mul]
  apply congr_sum
  intro i _
  apply congr_sum
  intro a _
  refine Eq.trans ?_ (pick _ (List.nodup_finRange _) k (List.mem_finRange _)
    (fun z => W (i,a,z) * F (i,a) y.1 * delta j y.2))
  apply congr_sum
  intro b _
  refine Eq.trans ?_ (pick _ (List.nodup_finRange _) j (List.mem_finRange _)
    (fun d => delta k b * (W (i,a,b) * F (i,a) y.1 * delta d y.2)))
  apply congr_sum
  intro d _
  have h : (delta b k : K) = delta k b := by simp [delta,eq_comm]
  rw [h]
  grind

end
end ThinMatmul.PackedBranch.Parallel
