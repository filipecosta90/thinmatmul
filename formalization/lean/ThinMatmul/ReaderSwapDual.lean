import ThinMatmul.ReaderSwapBasis

/-!
# Dual basis on the other reader

On the second move the change of copy basis is a product of disjoint
shears. Its inverse transpose adds the low coordinates into the pivots.
The two readers' changes cancel in the sum over all copy coordinates.
-/

namespace ThinMatmul.ReaderSwap
open ThinMatmul.Panel Lean.Grind
universe u
variable {K : Type u} [CommRing K] {n : Nat} {second : Bool}

section Shear
variable {I : Type} [DecidableEq I]

def transport (src dst : Fin n → I) (x : I → K) (z : I) : K :=
  total (List.finRange n) fun i => if dst i = z then x (src i) else 0

theorem transport_at (src dst : Fin n → I) (inj : ∀ i j, dst i = dst j → i = j)
    (x : I → K) (j : Fin n) : transport src dst x (dst j) = x (src j) := by
  refine Eq.trans ?_ ((total_delta _ (List.nodup_finRange n) j (x (src j))).trans
    (ite_eq_left (List.mem_finRange _)))
  apply total_congr
  intro i _
  by_cases h : dst i = dst j
  · rw [inj i j h]
    simp
  · have : j ≠ i := fun e => h (congrArg dst e.symm)
    simp [h,this]

theorem transport_off (src dst : Fin n → I) (x : I → K) (z : I)
    (h : ∀ i, dst i ≠ z) : transport src dst x z = 0 := by
  simp [transport,h,total_zero]

theorem transport_dot (src dst : Fin n → I) (x y : I → K)
    (l : List I) (nd : l.Nodup) (mem : ∀ i, dst i ∈ l) :
    total l (fun z => transport src dst x z * y z) =
      total (List.finRange n) (fun i => x (src i)*y (dst i)) := by
  let f := fun z (i : Fin n) => if dst i = z then x (src i)*y (dst i) else 0
  refine Eq.trans ?_ ((exchange l (List.finRange n) f).trans ?_)
  · apply total_congr
    intro z _
    refine Eq.trans (through_total _ _ (fun w => w * y z) (by intros; grind)) ?_
    apply total_congr
    intro i _
    unfold f
    split <;> grind
  · apply total_congr
    intro i _
    exact (total_delta _ nd (dst i) _).trans (ite_eq_left (mem i))

theorem cancel_shear (e f : Fin n → I) (separate : ∀ i j, e i ≠ f j)
    (l : List I) (nd : l.Nodup) (mem : ∀ i, i ∈ l) (x y : I → K) :
    total l (fun z => (x z - transport e f x z) * (y z + transport f e y z)) =
    total l (fun z => x z * y z) := by
  have h (z : I) : transport e f x z * transport f e y z = 0 := by
    by_cases hit : ∃ i, e i = z
    · obtain ⟨i,rfl⟩ := hit
      rw [transport_off e f x (e i) (fun j eq => separate i j eq.symm)]
      grind
    · rw [transport_off f e y z (fun j eq => hit ⟨j,eq⟩)]
      grind
  let g := fun z => x z*y z + transport f e y z*x z - transport e f x z*y z
  have eq : total l g = total l (fun z => x z*y z) := by
    unfold g
    rw [total_sub,total_add,transport_dot f e y x l nd (fun _ => mem _),
      transport_dot e f x y l nd (fun _ => mem _)]
    simp only [CommSemiring.mul_comm (y _)]
    grind
  refine Eq.trans ?_ eq
  apply total_congr
  intro z _
  have := h z
  unfold g
  grind
end Shear

def shear (hn : 0 < n) : {s : Bool} → (Copy s n → K) → Copy s n → K
  | false, x => x
  | true, x => fun z => x z - transport (n := n) (pivot (second := true) hn) (low hn) x z

def dual (hn : 0 < n) : {s : Bool} → (Copy s n → K) → Copy s n → K
  | false, y => y
  | true, y => fun z => y z + transport (low hn) (pivot (second := true) hn) y z

theorem dual_cancel (hn : 0 < n) (x y : Copy second n → K) :
    total (allCopies second n) (fun z => shear hn x z * dual hn y z) =
    total (allCopies second n) (fun z => x z * y z) := by
  cases second with
  | false => rfl
  | true => exact cancel_shear _ _ (pivot_ne_low hn) _ (all_nodup _ _) all_mem x y

/-- In the input coordinates to the shear, a lift is supported only on
    the pivots. -/
def load (g : Exchange K second n) (k : Fin (n+1)) (z : Copy second n) : K :=
  if z.2.val = n then read g z.1.val k.val else 0

theorem load_pivot (hn : 0 < n) (g : Exchange K second n) (k : Fin (n+1))
    (i : Fin (a1 second n)) : load g k (pivot hn i) = g (i,k) := by
  simp [load,pivot,inside g _ _ i.isLt k.isLt]

theorem shear_load (hn : 0 < n) (g : Exchange K second n) (k : Fin (n+1))
    (z : Copy second n) : shear hn (load g k) z = directions g z k := by
  cases second with
  | false => simp [directions,shear,load]; grind
  | true =>
    by_cases h : z.2.val+1 = n ∧ 0 < z.1.val
    · let i : Fin n := ⟨z.1.val-1,by omega⟩
      have e : low hn i = z := by
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · simp [low,i]
          omega
        · simp [low]
          omega
      rw [← e,lows]
      simp only [shear]
      rw [transport_at (n := n) _ _ (fun _ _ => low_inj hn),load_pivot]
      simp [load,low,show n-1 ≠ n by omega]
      grind
    · have none (i : Fin n) : low hn i ≠ z := by
        intro e
        subst z
        simp [low] at h
        omega
      simp only [shear]
      rw [transport_off _ _ _ z none]
      simp [directions,load,h]

theorem shear_ordinary (hn : 0 < n) (x : Array K second n) (ok : Ordinary hn x)
    (k : Fin (n+1)) (z : Copy second n) :
    shear hn (fun t => x t k) z = x z k := by
  cases second with
  | false => rfl
  | true =>
    have h (i : Fin (a1 true n)) : x (pivot hn i) k = 0 := ok (i,k)
    simp [shear,transport,h,total_zero]
    grind

end ThinMatmul.ReaderSwap
