import ThinMatmul.PackedBranchRoute

/-!
# Aligning the permutation and the polynomial tensor

The source is an ordinary shift tensor with an independent dot
on the two readers. Relabeling regroups the polynomial, copy and
repetition coordinates to feed the parallel-copies split.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.ReaderSwap
universe u
variable {K : Type u} [CommRing K] {s : Bool} {n v w a b c r : Nat}

abbrev tape (K : Type u) [CommRing K] (a b c : Nat) (q : Bool) : Tensor K where
  X := Fin (a+1)
  Y := Fin (if q then c+a else b)
  Z := Fin (if q then c else b+a)
  xs := List.finRange _
  ys := List.finRange _
  zs := List.finRange _
  coeff t i j := if (if q then i.val = t.val + j.val else i.val + t.val = j.val) then 1 else 0

theorem tape_nd (a b c : Nat) (q : Bool) : (tape K a b c q).Distinct :=
  ⟨List.nodup_finRange _,List.nodup_finRange _,List.nodup_finRange _⟩

def regroupCell {L : Nat} (x : Cell (n+1) (p s n) L × Fin v) :
    Fin L × Copy s n × Fin v := (x.1.2.2,(x.1.1,x.1.2.1),x.2)

theorem regroupCell_mem {L : Nat} (x : Cell (n+1) (p s n) L × Fin v) :
    regroupCell (s:=s) x ∈ PackedDigit.cross (List.finRange L)
      (PackedDigit.cross (allCopies s n) (List.finRange v)) :=
  mem_pair (List.mem_finRange _) (mem_pair (all_mem _) (List.mem_finRange _))

theorem regroupCell_eq (t : Fin (a+1)) (x : Cell (n+1) (p s n) b × Fin v)
    (y : Cell (n+1) (p s n) (b+a) × Fin v) :
    (if x.1.2.2.val+t.val = y.1.2.2.val then (1:K) else 0) *
      (delta (regroupCell (s:=s) x).2.1 (regroupCell (s:=s) y).2.1 * delta x.2 y.2) =
    delta (move t x.1) y.1 * delta x.2 y.2 := by
  simp only [regroupCell,delta,move,Prod.ext_iff,Fin.ext_iff]
  grind

noncomputable section
open scoped Classical

def regroup (K : Type u) [CommRing K] (s : Bool) (n v a b r : Nat) :
    Restriction ((tape K a (b+r) 0 false).prod (board K s n v))
      ((root K (n+1) (p s n) a b r).prod (index K v)) := by
  have nd : (board K s n v).Distinct := (pair_nd (all_nodup s n)).prod (index_nd _)
  refine ⟨_,route_valid (B:=(root K (n+1) (p s n) a b r).prod (index K v))
    ((tape_nd a (b+r) 0 false).prod nd) (fun t => (t.1,(),()))
    (regroupCell (s:=s)) (regroupCell (s:=s)) ?_ (fun _ _ => regroupCell_mem _) (fun _ _ => regroupCell_mem _) ?_⟩
  · intro t _
    exact mem_pair (List.mem_finRange _) (mem_pair (by simp [pairTensor]) (by simp [index,pairTensor]))
  · intro t _ x _ y _
    exact regroupCell_eq (s:=s) t.1 x y

def parent (K : Type u) [CommRing K] (s : Bool) (hn : 0 < n) (w a b r : Nat) :=
  (tape K a (b+r) 0 false).prod (pairTensor K (reserve s hn w))

theorem parent_nd (s : Bool) (hn : 0 < n) (w a b r : Nat) :
    (parent K s hn w a b r).Distinct :=
  (tape_nd ..).prod (pair_nd (reserve_nd ..))

def start (K : Type u) [CommRing K] (hn : 0 < n) (ready : Ready s n v) (crop : v ≤ w)
    (a b r : Nat) : Restriction (parent K s hn w a b r)
      ((root K (n+1) (p s n) a b r).prod (index K v)) :=
  ((Restriction.pass (tape_nd a (b+r) 0 false)).parallel (prepare K hn ready crop)).thenDo
    (regroup K s n v a b r)

end
end ThinMatmul.PackedBranch.Parallel
