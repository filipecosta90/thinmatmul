import ThinMatmul.PackedBranchSplit
import ThinMatmul.MultiHistory

/-!
# Selecting a reserved factor of a pooled dot

Q is the size of the part left untouched in this batch. It can
carry skipped digits, digits still reserved for later batches, and
the results of earlier splits. Its size is supplied explicitly so
that the only necessary rounding is at block entry.
-/
namespace ThinMatmul.PackedBranch
open Lean.Grind ThinMatmul.Panel ThinMatmul.Interpolate ThinMatmul.BatchRestriction
open ThinMatmul.MultiTensor ThinMatmul.DisjointRecovery ThinMatmul.BatchCanonical
open ThinMatmul.PackedDigit (cross cross_length cross_nodup)
universe u
variable {K : Type u} [CommRing K] {I Q V s p a b r : Nat}

def reserve (K : Type u) [CommRing K] (I Q : Nat) : Tensor K where
  X := Fin I
  Y := Fin I × Fin Q
  Z := Fin I × Fin Q
  xs := List.finRange I
  ys := cross (List.finRange I) (List.finRange Q)
  zs := cross (List.finRange I) (List.finRange Q)
  coeff x y z := if x = y.1 ∧ y.1 = z.1 ∧ y.2 = z.2 then 1 else 0

theorem reserve_nd (I Q : Nat) : (reserve K I Q).Distinct :=
  ⟨List.nodup_finRange _,cross_nodup (List.nodup_finRange _) (List.nodup_finRange _),
    cross_nodup (List.nodup_finRange _) (List.nodup_finRange _)⟩

abbrev oldHeld (s a I : Nat) := Digits s (a+1) × Fin I
abbrev oldReader (s p b I Q : Nat) := Word s (Cell p b) × Fin I × Fin Q

def readHeld (x : oldHeld s a I) : Held I s := (x.2,fun i => (x.1 i).val)

variable (room : Q*(p+1)^s ≤ V)

def digitIndex (j : Fin Q) (u : Digits s (p+1)) : Fin V :=
  let k : Fin (dotCount V p s) := Fin.castLE ((Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos p))).mpr room) j
  dotIndex k u

theorem digit_eq (i j : Fin Q) (u v : Digits s (p+1)) :
    digitIndex room i u = digitIndex room j v ↔ i = j ∧ u = v := by
  dsimp only [digitIndex]
  rw [dot_eq]
  simp only [Fin.ext_iff]
  rfl

def readOld (y : oldReader s p b I Q) : BatchCanonical.Reader I V s :=
  (y.2.1,digitIndex room y.2.2 (fun i => (y.1 i).1),fun i => (y.1 i).2.val)

theorem old_member (y : oldReader s p b I Q) :
    readOld room y ∈ cross (List.finRange I) (cross (List.finRange V) (axes s (fun _ => b))) :=
  MultiState.reader_mem.mpr fun i => (y.1 i).2.isLt

theorem parent_eq (x : oldHeld s a I) (y : oldReader s p (b+r) I Q)
    (z : oldReader s p (b+r+a) I Q) :
    (roots K I V s a b r).coeff (readHeld x) (readOld room y) (readOld room z) =
      ((source K s p a b r).prod (reserve K I Q)).coeff x y z := by
  simp only [roots,state,readHeld,readOld,digit_eq,Tensor.prod,source,reserve,base_eq]
  split <;> split <;> split <;> grind

noncomputable section
open scoped Classical

def take (K : Type u) [CommRing K] (I a b r : Nat) (room : Q*(p+1)^s ≤ V) :
    Restriction (roots K I V s a b r) ((source K s p a b r).prod (reserve K I Q)) := by
  refine ⟨_,route_valid (B:= (source K s p a b r).prod (reserve K I Q))
    (A:=roots K I V s a b r) (state_distinct ..) readHeld (readOld room) (readOld room)
    (fun x _ => MultiState.held_mem.mpr (fun i => (x.1 i).isLt))
    (fun y _ => old_member room y) (fun z _ => old_member room z) ?_⟩
  exact fun x _ y _ z _ => parent_eq room x y z

end
end ThinMatmul.PackedBranch
