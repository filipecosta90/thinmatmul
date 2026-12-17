import ThinMatmul.SignedPanel

/-!
Separate scans on the same panel plan. A separate scan of length d
charges at most 10d operations per entry in either direction. All
other charges, including padding, remain as in the shared plan.
-/
namespace ThinMatmul.Panel
open Lean.Grind ThinMatmul.DisjointRecovery ThinMatmul.Universal
universe u
variable {a b Q s n : Nat} {K : Type u} [CommRing K]

namespace Batch
variable (B : Batch Q s n)

def separateSmall (K : Type u) [CommRing K] :=
  separateScanner B.alpha B.nd B.t (indices B.alpha B.d).length K

def separateBig (K : Type u) [CommRing K] :=
  separateScanner B.alpha B.nd B.d (storage B.alpha B.t).length K

def separateRun (X : Fin Q → Fin s → Fin s → K) (Y : Fin Q → Fin s → Fin n → K) :=
  let T := fastProducts B.alpha B.z B.ss B.C (B.separateSmall K) (B.separateBig K)
    Plan.ringProduct (B.left X) (B.right Y)
  let R := fastRead B.alpha B.z B.C (B.separateBig K) T
  fun (j : Fin Q) (r : Fin s) (k : Fin n) =>
    let h := pick (indices B.alpha B.t) B.enough j
    let row := selectRow B.alpha B.z B.ps (B.C h) r
    linear (fun key => R key h row) (B.signedForm j k)

def separateTiled (X : Fin a → Fin b → K) (Y : Fin b → Fin n → K) :=
  let T := (tileList a b Q s).map fun p => (p,B.separateRun (xTile X p.1 p.2) (yTile Y p.2))
  fun (i : Fin a) (k : Fin n) => total (List.range (count b s)) (fun y =>
    ScanCircuit.lookup (i.val / s / Q,y) (fun _ _ _ => 0) T
      ⟨i.val / s % Q, Nat.mod_lt _ B.pq⟩ ⟨i.val % s, Nat.mod_lt _ B.ps⟩ k)

def separateWork (K : Type u) [CommRing K] :=
  (B.separateSmall K).forwardCost + 2 * (B.separateBig K).forwardCost +
  (B.separateBig K).backwardCost +
  (storage B.alpha B.t).length * ((extra B.alpha B.d).length * Q) +
  2 * B.cost + B.recoveryCost

theorem separate_correct (r : B.Ready) :
    B.separateRun = B.run (Plan.ringProduct (K := K)) := by
  have small : (B.separateSmall K).Valid (10*B.t) :=
    separate_scanner _ _ r.large _ _
  have big : (B.separateBig K).Valid (10*B.d) :=
    separate_scanner _ _ r.large _ _
  funext X Y j i k
  unfold separateRun signedForm run table fromTable
  dsimp only
  rw [fastProducts_eq B.alpha B.nd _ _ _ _ _ _ _ _ small big B.half r.far]
  have hk := B.sep.2.1 (pick B.ss B.room k) (List.getElem_mem _)
  refine only_congr _ (recovery_in_storage B.alpha _ _ _ hk) _ _ ?_
  intro key hkey
  exact fastRead_eq B.alpha B.nd B.z _ _ big B.half _ key hkey _ _ (free_clip ..)

theorem separate_bound (r : B.Ready) : B.separateWork K ≤ 100*B.d*(Q*s*s) := by
  have small : (B.separateSmall K).Valid (10*B.t) :=
    separate_scanner _ _ r.large _ _
  have big : (B.separateBig K).Valid (10*B.d) :=
    separate_scanner _ _ r.large _ _
  have ht : 0 < B.d ∧ B.t ≤ B.d := by have := r.size; have := B.sep.1; omega
  have x : (B.separateSmall K).forwardCost ≤ 10*B.d*(Q*s*s) := by
    apply Nat.le_trans small.1
    rw [indices_size,r.full,← B.many,Nat.mul_assoc (10*B.t),Nat.mul_comm (s*s) Q,← Nat.mul_assoc Q]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht.2)
  have f : 10*B.d * (storage B.alpha B.t).length * B.alpha.size^B.d ≤ 20*B.d*(Q*s*s) := by
    rw [r.full]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ r.storage_length.2))
    rw [show 20 = 10 * 2 by decide]
    exact Nat.le_of_eq (by ac_rfl)
  have y := Nat.le_trans big.1 f
  have z := Nat.le_trans big.2.1 f
  have := r.products
  have := r.feed
  have := r.recovery
  have := Nat.le_mul_of_pos_left (Q*s*s) ht.1
  rw [Nat.mul_assoc 10] at x
  rw [Nat.mul_assoc 20] at y z
  rw [separateWork,Nat.mul_assoc 100]
  omega

theorem separate_tiled_work (r : B.Ready) (ha : Q*s ≤ a) (hb : s ≤ b) :
    (tileList a b Q s).length * B.separateWork K + a*n*count b s ≤ 500*B.d*a*b := by
  have tiles : count a (Q*s) * count b s * (Q*s*s) ≤ (2*a)*(2*b) := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul (pad_le_two ha) (pad_le_two hb))
    ac_rfl
  have add : a*n*count b s ≤ a*(2*b) := by
    rw [Nat.mul_assoc,Nat.mul_comm n]
    exact Nat.mul_le_mul_left a (Nat.le_trans
      (Nat.mul_le_mul_left _ r.dims.2.2.2.1) (pad_le_two hb))
  have hd : 0 < B.d := by have := r.size; have := r.width; omega
  rw [tileList_length]
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (B.separate_bound r)) add)
  rw [← Nat.mul_assoc,Nat.mul_comm _ (100*B.d),Nat.mul_assoc (100*B.d)]
  apply Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ tiles) _)
  have h := Nat.le_mul_of_pos_left (a*b) hd
  grind

end Batch

namespace Plan
variable (R : Plan a b n)

def separate (X : Fin a → Fin b → K) (Y : Fin b → Fin n → K) :=
  match R with
  | .direct => (Plan.direct : Plan a b n).eval X Y
  | .tiled B => B.separateTiled X Y

def separateWork (K : Type u) [CommRing K] :=
  match R with
  | .direct => 2*(a*b*n)
  | .tiled (Q := Q) (s := s) B =>
      (Batch.tileList a b Q s).length * B.separateWork K + a*n*count b s

theorem separate_correct (F : Fast K R) (ok : F.Valid) :
    R.separate = R.eval (K := K) := by
  cases F with
  | direct => rfl
  | tiled B P =>
    funext X Y
    rw [separate,Batch.separateTiled,B.separate_correct ok.1]
    rfl

end Plan
end ThinMatmul.Panel
