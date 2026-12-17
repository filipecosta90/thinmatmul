import RamFlatRoutes

/-! Visits to construct bucket routes. The forward table does one
key scan per lane, a length scan and at most one bucket traversal.
The reverse table does two such bucket searches and one search in
the task list, using a common linear scan to number requests. -/
namespace ThinMatmul.WordRAM.Flat.Routes
open Straight PowerFormula
variable {A Q : Type} [DecidableEq A] [DecidableEq Q]
  {a b k t : ℕ} (F : Batched a b k A Q)

def count (t : ℕ) := F.pool.size + F.wires.size + t + 1

def bucketPrice (x : A) :=
  1 + F.wires.size + 2*(Group.bucket F.key F.wires.entries x).length

def taskPrice (t : ℕ) :=
  (F.pool.entries.map (bucketPrice F)).sum + 2*(F.tasks t).length

def forwardPrice (t : ℕ) :=
  ((F.tasks t).map fun p => 1+t*bucketPrice F p.1).sum

def backPrice (t : ℕ) :=
  (F.wires.entries.map fun q => 4+2*bucketPrice F (F.key q) + (F.tasks t).length).sum

def visits (t : ℕ) := taskPrice F t + forwardPrice F t + backPrice F t

omit [DecidableEq Q] in
theorem groups (ht : 0<t) : (F.tasks t).length ≤ F.pool.size + F.wires.size := by
  apply Nat.le_of_mul_le_mul_right _ ht
  rw [add_mul]
  exact (Group.grouping F.key F.wires.entries _ F.no_keys t).trans
    (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ ht) _)

private theorem listSum {I : Type} (l : List I) (f : I → ℕ) {m : ℕ} (h : ∀ x, f x ≤ m) :
    (l.map f).sum ≤ l.length*m := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul,add_comm]
    exact Nat.add_le_add ih (h _)

omit [DecidableEq Q] in
theorem bucket_bound (t : ℕ) (x : A) : bucketPrice F x ≤ 3*count F t := by
  have bound : (Group.bucket F.key F.wires.entries x).length ≤ F.wires.size :=
    List.length_filter_le _ _
  unfold bucketPrice count
  omega

theorem size_routes (ht : 0<t) :
    (route F ht).1.length ≤ count F t ∧
    (∀ p ∈ (route F ht).1, p.2.length = t) ∧
    (route F ht).2.length ≤ count F t := by
  simp only [route,List.length_map]
  refine ⟨(groups F ht).trans (by unfold count;omega),?_,?_⟩
  · intro p hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    exact List.length_ofFn
  change F.wires.size ≤ _
  unfold count;omega

omit [DecidableEq Q] in
theorem visits_bound (ht : 0<t) : visits F t ≤ 32*(count F t)^3 := by
  let n := count F t
  have one : 1 ≤ n := by unfold n count;omega
  have pool : F.pool.entries.length ≤ n :=
    show F.pool.size ≤ n by unfold n count;omega
  have terms : F.wires.entries.length ≤ n :=
    show F.wires.size ≤ n by unfold n count;omega
  have span : t ≤ n := by unfold n count;omega
  have g : (F.tasks t).length ≤ n := (groups F ht).trans (by unfold n count;omega)
  have scan : taskPrice F t ≤ 3*n^2 + 2*n := by
    apply Nat.add_le_add _ (Nat.mul_le_mul_left _ g)
    refine (listSum _ _ (bucket_bound F t)).trans ?_
    exact (Nat.mul_le_mul_right _ pool).trans (le_of_eq (by unfold n;ring))
  have cost (x : A) : bucketPrice F x ≤ 3*n := bucket_bound F t x
  have front : forwardPrice F t ≤ n*(1+n*(3*n)) := by
    apply le_trans _ (Nat.mul_le_mul_right _ g)
    exact listSum _ _ fun p => Nat.add_le_add_left (Nat.mul_le_mul span (cost p.1)) _
  have rev : backPrice F t ≤ n*(4+2*(3*n)+n) := by
    apply le_trans _ (Nat.mul_le_mul_right _ terms)
    exact listSum _ _ fun q => Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (cost _)) _) g
  change visits F t ≤ 32*n^3
  rw [visits]
  have n₁ := Nat.le_self_pow (by decide : 3 ≠ 0) n
  have n₂ := Nat.pow_le_pow_right one (by decide : 2 ≤ 3)
  nlinarith only [scan,front,rev,n₁,n₂,Nat.zero_le (n^3)]

end ThinMatmul.WordRAM.Flat.Routes
