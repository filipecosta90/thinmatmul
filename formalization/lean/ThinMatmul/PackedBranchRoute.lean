import ThinMatmul.PackedBranchBasis

/-!
# Rounding and swapping the shared reader index

First crop the common index and exchange its low digit with the
class digit. After the permutation, the copy basis changes once per
repetition. All these operations precede the choice of branch.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.ReaderSwap
open ThinMatmul.PackedDigit (cross cross_nodup cross_length)
universe u
variable {K : Type u} [CommRing K] {s : Bool} {n v w : Nat}
noncomputable section

/-- Recover the disjoint class and the index in its ordered list. -/
def classify (hn : 0 < n) (x : Copy s n) : {i : Digit s n // coordinate hn i = x} := by
  by_cases h : x ∈ ordinaryList s hn
  · have b := List.idxOf_lt_length_of_mem h
    exact ⟨⟨false,⟨_,by change (ordinaryList s hn).idxOf x < a0 s n; rwa [ordinary_length] at b⟩⟩,List.getElem_idxOf b⟩
  · have hit : x ∈ pivotList s hn := by
      obtain ⟨j,e⟩ := Classical.byContradiction (mt (ordinary_mem hn x).mpr h)
      exact List.mem_map.mpr ⟨_,List.mem_finRange j,e⟩
    have b := List.idxOf_lt_length_of_mem hit
    have k : (pivotList s hn).idxOf x < a1 s n := by
      simpa only [show (pivotList s hn).length = a1 s n by simp [pivotList]] using b
    refine ⟨⟨true,⟨_,k⟩⟩,?_⟩
    have q := List.getElem_idxOf b
    simp only [pivotList,List.getElem_map,List.getElem_finRange] at q
    exact q

def identify (hn : 0 < n) (x : Copy s n) : Digit s n :=
  (classify hn x).1

@[simp] theorem coord_identify (hn : 0 < n) (x : Copy s n) :
    coordinate hn (identify hn x) = x := (classify hn x).2

@[simp] theorem identify_coord (hn : 0 < n) (z : Digit s n) :
    identify hn (coordinate hn z) = z := coordinate_inj hn _ _ (coord_identify hn _)

def digits (s : Bool) (hn : 0 < n) := (allCopies s n).map (identify hn)

theorem digits_nd (s : Bool) (hn : 0 < n) : (digits s hn).Nodup :=
  List.Pairwise.map _ (fun i j ne e => ne (by simpa using congrArg (coordinate hn) e))
    (all_nodup s n)

theorem digits_mem (hn : 0 < n) (z : Digit s n) : z ∈ digits s hn :=
  List.mem_map.mpr ⟨_,all_mem _,identify_coord hn z⟩

def reserve (s : Bool) (hn : 0 < n) (w : Nat) := cross (digits s hn) (List.finRange w)

theorem reserve_len (s : Bool) (hn : 0 < n) (w : Nat) :
    (reserve s hn w).length = (n+1)*p s n*w := by
  simp [reserve,digits,allCopies,cross_length]

theorem reserve_mem (hn : 0 < n) (z : Digit s n × Fin w) : z ∈ reserve s hn w :=
  mem_pair (digits_mem hn _) (List.mem_finRange _)

theorem reserve_nd (s : Bool) (hn : 0 < n) (w : Nat) : (reserve s hn w).Nodup :=
  cross_nodup (digits_nd _ _) (List.nodup_finRange _)

def unrouted (hn : 0 < n) (ready : Ready s n v) (crop : v ≤ w)
    (z : Copy s n × Fin v) : Digit s n × Fin w :=
  let t := ReaderSwap.route hn ready (identify hn z.1,z.2)
  (t.1,Fin.castLE crop t.2)

theorem unrouted_inj (hn : 0 < n) (ready : Ready s n v) (crop : v ≤ w) :
    Function.Injective (unrouted hn ready crop) := by
  intro i j e
  have e₁ := congrArg Prod.fst e
  have h : ReaderSwap.route hn ready (identify hn i.1,i.2) =
           ReaderSwap.route hn ready (identify hn j.1,j.2) :=
    Prod.ext e₁ (Fin.ext (congrArg (fun z => z.2.val) e))
  have h' := congrArg (ReaderSwap.route hn ready) h
  rw [route_twice,route_twice] at h'
  have e₂ := congrArg Prod.snd h'
  exact Prod.ext (by simpa using congrArg (fun z => coordinate hn z.1) h') e₂

theorem unrouted_eq (hn : 0 < n) (ready : Ready s n v) (crop : v ≤ w)
    (z : Digit s n × Fin v) :
    let t := ReaderSwap.route hn ready z
    unrouted hn ready crop (coordinate hn t.1,t.2) = (z.1,Fin.castLE crop z.2) := by
  simp only [unrouted,identify_coord]
  exact congrArg (fun t => (t.1,Fin.castLE crop t.2)) (route_twice hn ready z)

theorem products_eq {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : A × B → C) (inj : Function.Injective f) (x y : A × B) :
    (delta (f x) (f y) : K) = delta x.1 y.1 * delta x.2 y.2 := by
  have iff : f x = f y ↔ x = y := ⟨fun e => inj e,congrArg f⟩
  rw [← MultiTensor.Rank.delta_pair]
  simp [delta,iff]

abbrev board (K : Type u) [CommRing K] (s : Bool) (n v : Nat) :=
  (pairTensor K (allCopies s n)).prod (index K v)

def shuffle (K : Type u) [CommRing K] (hn : 0 < n) (ready : Ready s n v) (crop : v ≤ w) :
    Restriction (pairTensor K (reserve s hn w)) (board K s n v) :=
  ⟨_,route_valid (B:=board K s n v) (pair_nd (reserve_nd s hn w))
    (fun _ => ()) (unrouted hn ready crop) (unrouted hn ready crop)
    (fun _ _ => by simp [pairTensor]) (fun _ _ => reserve_mem hn _)
    (fun _ _ => reserve_mem hn _)
    (fun _ _ x _ y _ => products_eq _ (unrouted_inj hn ready crop) x y)⟩

def prepare (K : Type u) [CommRing K] (hn : 0 < n) (ready : Ready s n v) (crop : v ≤ w) :
    Restriction (pairTensor K (reserve s hn w)) (board K s n v) :=
  (shuffle K hn ready crop).thenDo ((basis K s hn).keep (index_nd v))

end
end ThinMatmul.PackedBranch.Parallel
