import Std

/-!
A common copy schedule for the two digit tests. A copy fixes one
integer on each leg independently. Distinct triples are used once.
-/
namespace ThinMatmul.PackedDigit
abbrev Triple := Int × Int × Int

def cross {α β : Type} (l : List α) (r : List β) : List (α × β) :=
  l.flatMap fun a => r.map (fun b => (a,b))

theorem cross_nodup {α β : Type} {l : List α} {r : List β}
    (hl : l.Nodup) (hr : r.Nodup) : (cross l r).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
  · intro a _
    exact List.Pairwise.map _ (fun _ _ ne e => ne (congrArg Prod.snd e)) hr
  · apply List.Pairwise.imp _ hl
    intro a b ne p hp q hq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hq
    exact fun eq => ne (congrArg Prod.fst eq)

theorem cross_length {α β : Type} (l : List α) (r : List β) :
    (cross l r).length = l.length * r.length := by
  simp [cross, List.length_flatMap, List.map_const', List.sum_replicate_nat]

theorem mem_cross {α β : Type} {l : List α} {r : List β} {a : α} {b : β} :
    (a,b) ∈ cross l r ↔ a ∈ l ∧ b ∈ r := by
  simp [cross, List.mem_flatMap]

def interval (lo : Int) (n : Nat) := (List.range n).map fun (i : Nat) => lo + (i:Int)

theorem interval_nodup (lo : Int) (n : Nat) : (interval lo n).Nodup := by
  apply List.Pairwise.map _ _ List.nodup_range
  intro i j h e
  omega

theorem mem_interval {lo x : Int} {n : Nat} : x ∈ interval lo n ↔ lo ≤ x ∧ x < lo+n := by
  simp only [interval, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · intro h
    exact ⟨(x-lo).toNat, by omega, by omega⟩

def copies (lo : Int) (n : Nat) (test : Triple → Bool) :=
  let l := interval lo n
  (cross l (cross l l)).filter test

theorem copies_length (lo : Int) (n : Nat) (test : Triple → Bool) :
    (copies lo n test).length ≤ n^3 := by
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [cross_length, cross_length, show (interval lo n).length = n by simp [interval]]
  exact Nat.le_of_eq (by grind)

theorem copies_nodup (lo : Int) (n : Nat) (test : Triple → Bool) :
    (copies lo n test).Nodup :=
  List.Sublist.nodup List.filter_sublist (cross_nodup (interval_nodup _ _)
    (cross_nodup (interval_nodup _ _) (interval_nodup _ _)))

theorem copies_count {lo : Int} {n : Nat} (test : Triple → Bool) {x y z : Int}
    (hx : lo ≤ x ∧ x < lo+n) (hy : lo ≤ y ∧ y < lo+n) (hz : lo ≤ z ∧ z < lo+n) :
    (copies lo n test).count (x,y,z) = if test (x,y,z) then 1 else 0 := by
  rw [(copies_nodup _ _ _).count]
  simp only [copies, List.mem_filter, mem_cross, mem_interval, hx, hy, hz, and_self, true_and]

end ThinMatmul.PackedDigit
