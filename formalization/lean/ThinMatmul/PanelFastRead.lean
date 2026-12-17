import ThinMatmul.PanelFastProduct

/-!
# Reading the product table with one scan and one scatter

All row sums of the main products are computed simultaneously.
A correction is scattered to its unique target row. At most one
subtraction per leaf of a recovery is then needed.
-/

namespace ThinMatmul.Panel
open Lean.Grind ThinMatmul.DisjointRecovery ThinMatmul.Universal ThinMatmul.ScanCircuit
open ThinMatmul.Transpose
universe u
variable {D H I J : Type} {d t M : Nat} {K : Type u} [CommRing K]

theorem sum_flat (l : List I) (f : I → List J) (x : J → K) :
    total (l.flatMap f) x = total l (fun i => total (f i) x) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,total_append,total_cons,ih]

theorem scatter_sum [DecidableEq J] (l : List I) (f : I → J) (x : I → K) (r : J) :
    scatter f x l r = total l (fun i => if r = f i then x i else 0) := by
  suffices ∀ v : J → K, l.foldl (fun a i => put a (f i) (a (f i) + x i)) v r =
      v r + total l (fun i => if r = f i then x i else 0) by
    simpa [scatter,AddCommMonoid.zero_add] using this (fun _ => 0)
  intro v
  induction l generalizing v with
  | nil => simp [AddCommMonoid.add_zero]
  | cons i l ih =>
    rw [List.foldl_cons,ih,total_cons]
    by_cases h : r = f i <;> simp [put,h] <;> grind

variable [DecidableEq D]

def target (C : H → Mask d) : Slot d D H → Option (H × Key d D)
  | .inl _ => none
  | .inr (j,_,m) => some (j,hide (C j) m)

theorem scatter_corrections [DecidableEq H] (xs : List (Word d D)) (hs : List H)
    (C : H → Mask d) (x : Slot d D H → K) (distinct : hs.Nodup)
    (j : H) (hj : j ∈ hs) (r : Key d D) :
    scatter (target C) x (slots xs hs C) (some (j,r)) =
    total (hs.filter (fun h => decide (h ≠ j))) (fun h =>
      total (groups xs (C j) (C h)) (fun m =>
        if hide (C j) m = r then x (.inr (j,h,m)) else 0)) := by
  rw [scatter_sum, slots, total_append, total_map, sum_flat]
  simp only [target,reduceCtorEq,ite_false,
    total_zero,AddCommMonoid.zero_add]
  refine Eq.trans ?_ ((total_delta hs distinct j _).trans (ite_eq_left hj))
  apply total_congr
  intro a _
  rw [sum_flat]
  by_cases e : j = a
  · subst a
    simp [total_map,eq_comm]
  · simp [total_map,e,total_zero]

variable (alpha : Schedule D) (nd : alpha.entries.Nodup) (z : D)
  (C : Word t D → Mask d)
  (T : Scanner alpha d (storage alpha t).length K)

local instance readSlotEq : DecidableEq (Slot d D (Word t D)) :=
  inferInstanceAs (DecidableEq (Word d D ⊕ Word t D × Word t D × Key d D))

def fastRead (table : List (Wire t d D × K)) :=
  let get := fun k a => lookup (k,a) 0 table
  let A := forwardLines (storage alpha t) T z (fun k i => get k (.inl i))
  let U := slots (indices alpha d) (indices alpha t) C
  let R := (storage alpha t).map fun k => (k,scatter (target C) (get k) U)
  fun k j r => A k r - lookup k (fun _ => 0) R (some (j,r))

include nd in
theorem fastRead_eq (ok : T.Valid M) (half : ∀ h, 2*card (C h) = d)
    (table : List (Wire t d D × K)) (k : Key t D) (hk : k ∈ storage alpha t)
    (j : Word t D) (r : Key d D) (hr : free r = C j) :
    fastRead alpha z C T table k j r =
    readBack (indices alpha d) (indices alpha t) C table k j r := by
  have em : r ∈ storage alpha d :=
    storage_covers alpha _ (.inl (by rw [hr]; have := half j; omega))
  unfold fastRead
  rw [forwardLines_eq _ _ nd ok _ _ k hk r em,lookup_map _ (fun k =>
    scatter (target C) (fun a => lookup (k,a) 0 table)
      (slots (indices alpha d) (indices alpha t) C)) _ hk,
    scatter_corrections _ _ _ _ (indices_nodup alpha nd t) j (indices_cover ..)]
  unfold marginal fiber
  rw [hr]
  rfl

end ThinMatmul.Panel
