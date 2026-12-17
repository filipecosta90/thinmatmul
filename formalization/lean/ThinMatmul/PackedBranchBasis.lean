import ThinMatmul.PackedBranchPower
import ThinMatmul.ReaderSwapRoute
import ThinMatmul.ReaderSwapDual

/-!
# The two copy basis changes in the split restriction

The old dot and shared index are independent of the held leg.
Apply the change from physical to class coordinates on the input
and its inverse transpose on the output. This direction matters
because the restriction matrices take child columns to parent rows.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.ReaderSwap
open ThinMatmul.ScanCircuit (sumOn)
universe u
variable {K : Type u} [CommRing K] {I : Type} [DecidableEq I] {s : Bool} {n : Nat}

abbrev pairTensor (K : Type u) [CommRing K] {I : Type} [DecidableEq I] (l : List I) :
    Tensor K := ⟨Unit,I,I,[()],l,l,fun _ => delta⟩

theorem pair_nd {l : List I} (nd : l.Nodup) : (pairTensor K l).Distinct :=
  ⟨by simp [pairTensor],nd,nd⟩

theorem pair_dot (l : List I) (nd : l.Nodup) (x y : I → K) :
    (pairTensor K l).form (fun _ => 1) x y = sumOn l (fun i => x i * y i) := by
  change sumOn l (fun i => sumOn l (fun j => delta i j * (1 * x i * y j))) + 0 = _
  rw [AddCommMonoid.add_zero]
  apply congr_sum
  intro i hi
  simp only [Semiring.one_mul]
  exact pick _ nd i hi (fun j => x i * y j)

abbrev index (K : Type u) [CommRing K] (v : Nat) := pairTensor K (List.finRange v)

theorem index_nd (v : Nat) : (index K v).Distinct := pair_nd (List.nodup_finRange _)

def classInput (hn : 0 < n) : {s : Bool} → (Copy s n → K) → Copy s n → K
  | false,x => x
  | true,x => fun z => x z + transport (n:=n) (pivot (second:=true) hn) (ReaderSwap.low hn) x z

def classOutput (hn : 0 < n) : {s : Bool} → (Copy s n → K) → Copy s n → K
  | false,x => x
  | true,x => fun z => x z - transport (ReaderSwap.low hn) (pivot (second:=true) hn) x z

theorem classes_dot (hn : 0 < n) (x y : Copy s n → K) :
    sumOn (allCopies s n) (fun z => classInput hn x z * classOutput hn y z) =
    sumOn (allCopies s n) (fun z => x z * y z) := by
  cases s with
  | false => rfl
  | true =>
    have h := cancel_shear (ReaderSwap.low hn) (pivot (second:=true) hn)
      (fun i j e => pivot_ne_low hn j i e.symm) _ (all_nodup _ _) all_mem y x
    refine Eq.trans ?_ (h.trans ?_) <;> exact congr_sum _ fun _ _ => CommSemiring.mul_comm _ _

theorem classInput_shear (hn : 0 < n) (x : Copy s n → K) :
    classInput hn (shear hn x) = x := by
  cases s with
  | false => rfl
  | true =>
    funext z
    have e : transport (n:=n) (pivot (second:=true) hn) (ReaderSwap.low hn) (shear hn x) z =
        transport (n:=n) (pivot (second:=true) hn) (ReaderSwap.low hn) x z := by
      apply Panel.total_congr
      intro i _
      simp only [shear]
      rw [transport_off _ _ _ (pivot (second:=true) hn i)
        (fun j h => pivot_ne_low hn i j h.symm)]
      grind
    simp only [classInput,e]
    rw [shear]
    grind

theorem classOutput_dual (hn : 0 < n) (x : Copy s n → K) :
    classOutput hn (dual hn x) = x := by
  cases s with
  | false => rfl
  | true =>
    funext z
    have e : transport (ReaderSwap.low hn) (pivot (second:=true) hn) (dual hn x) z =
        transport (ReaderSwap.low hn) (pivot (second:=true) hn) x z := by
      apply Panel.total_congr
      intro i _
      simp only [dual]
      rw [transport_off _ _ _ (ReaderSwap.low hn i) (fun j => pivot_ne_low hn j i)]
      simp [AddCommMonoid.add_zero]
    simp only [classOutput,e]
    rw [dual]
    grind

def basis (K : Type u) [CommRing K] (s : Bool) (hn : 0 < n) :
    Restriction (pairTensor K (allCopies s n)) (pairTensor K (allCopies s n)) where
  maps := ⟨fun _ _ => 1,fun i => classInput hn (delta i),fun j => classOutput hn (delta j)⟩
  valid _ _ i _ j _ := (pair_dot _ (all_nodup s n) _ _).trans
    ((classes_dot hn (delta i) (delta j)).trans
      ((pick _ (all_nodup s n) i (all_mem _) (delta j)).trans
        (by change delta (I:=Copy s n) j i = delta i j; simp [delta,eq_comm])))

end ThinMatmul.PackedBranch.Parallel
