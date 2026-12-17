import ThinMatmul.InterpolatePower
import ThinMatmul.PackedDigitSquare

/-!
# The evaluation and square-test restriction of one batch

Both readers already know h. Their new coordinates y,u are independent
inputs. The third leg is read at z=h+u. Each copy is restricted by
one integer label on each leg separately. The resulting coefficient
is one exactly for x=h and y=u.
-/

namespace ThinMatmul.Interpolate
open Lean.Grind ThinMatmul.Panel ThinMatmul.DisjointRecovery
open ThinMatmul.PackedDigit
universe u
variable {K : Type u} [Field K] {d m n : Nat}

def heldTag (x : Word d (Fin m)) :=
  ((List.finRange d).map (fun i => ((x i).val:Int)^2)).sum

def firstTag (h : Word d (Fin m)) (y : Word d (Fin n)) :=
  ((List.finRange d).map (fun i =>
    ((h i).val:Int)^2 + 2*(h i).val*(y i).val)).sum

def secondTag (h : Word d (Fin m)) (z : Word d (Fin n)) :=
  ((List.finRange d).map (fun i => (-2:Int)*(h i).val*(z i).val)).sum

def terms (x h : Word d (Fin m)) (y : Word d (Fin n)) :=
  (List.finRange d).map (fun i =>
    (⟨(x i).val,(y i).val,(digitSum x y i).val,(h i).val⟩ : Square.Term))

theorem tags (x h : Word d (Fin m)) (y : Word d (Fin n)) :
    Square.labels (terms x h y) =
      (heldTag x,firstTag h y,secondTag h (digitSum x y)) := by
  simp [terms,Square.labels,Square.xLeg,Square.yLeg,Square.zLeg,
    List.map_map,Function.comp_def,heldTag,firstTag,secondTag]

theorem tag_match (x h : Word d (Fin m)) (y : Word d (Fin n)) :
    (heldTag x,firstTag h y,secondTag h (digitSum x y)) ∈ Square.schedule d (max m n)
      ↔ x = h := by
  have ok : ∀ a ∈ terms x h y, Square.Valid (max m n) a := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    have := (x i).isLt
    have := (y i).isLt
    have := (h i).isLt
    simp only [Square.Valid,digitSum]
    omega
  have e := Square.count_test _ ok
  have l : (terms x h y).length = d := by simp [terms]
  have eq : (terms x h y).all (fun a => decide (a.x = a.h)) ↔ x = h := by
    simp [terms,List.all_eq_true,Int.ofNat_inj,Fin.ext_iff,funext_iff]
  have nd : (Square.schedule d (max m n)).Nodup := copies_nodup ..
  rw [l,tags,nd.count] at e
  split at e <;> split at e <;> simp_all

theorem sum_cancel (h : Word d (Fin m)) (y u : Word d (Fin n)) :
    digitSum h y = digitSum h u ↔ y = u := by
  simp [funext_iff,Fin.ext_iff,digitSum]

abbrev Address (d m n : Nat) := Triple × Word d (Fin (m+n-1))

def evaluations (d m n : Nat) : List (Address d m n) :=
  cross (Square.schedule d (max m n)) (indices (Schedule.fin (m+n-1)) d)

theorem evaluations_size (d m n : Nat) :
    (evaluations d m n).length =
      (Square.schedule d (max m n)).length * (m+n-1)^d := by
  rw [evaluations,cross_length,indices_size,Schedule.size_fin]

theorem evaluations_bound (d m n : Nat) :
    (evaluations d m n).length ≤
      (8*d*(max m n)^2+1)^3 * (m+n-1)^d := by
  rw [evaluations_size]
  exact Nat.mul_le_mul_right _ (Square.square_test _ _).1

variable (q : Fin (m+n-1) → K)

def held (a : Address d m n) (x : Word d (Fin m)) :=
  if heldTag x = a.1.1 then evaluate q a.2 x else 0

def first (a : Address d m n) (h : Word d (Fin m)) (y : Word d (Fin n)) :=
  if firstTag h y = a.1.2.1 then evaluate q a.2 y else 0

def second (a : Address d m n) (h : Word d (Fin m)) (u : Word d (Fin n)) :=
  if secondTag h (digitSum h u) = a.1.2.2 then interpolate q (digitSum h u) a.2 else 0

theorem restrict_one (distinct : Function.Injective q)
    (x h : Word d (Fin m)) (y u : Word d (Fin n)) (a : Triple) :
    total (indices (Schedule.fin (m+n-1)) d)
      (fun w => held q (a,w) x * first q (a,w) h y * second q (a,w) h u) =
      if (heldTag x,firstTag h y,secondTag h (digitSum h u)) = a
      then (if digitSum x y = digitSum h u then 1 else 0) else 0 := by
  obtain ⟨i,j,k⟩ := a
  by_cases hx : heldTag x = i
  · by_cases hy : firstTag h y = j
    · by_cases hz : secondTag h (digitSum h u) = k
      · simpa [held,first,second,hx,hy,hz] using power q distinct x y (digitSum h u)
      · simp [second,hz,Semiring.mul_zero,total_zero]
    · simp [first,hy,Semiring.mul_zero,Semiring.zero_mul,total_zero]
  · simp [held,hx,Semiring.zero_mul,total_zero]

theorem diagonal (distinct : Function.Injective q)
    (x h : Word d (Fin m)) (y u : Word d (Fin n)) :
    total (evaluations d m n)
      (fun a => held q a x * first q a h y * second q a h u) =
      if x = h ∧ y = u then 1 else 0 := by
  unfold evaluations cross
  rw [sum_flatMap]
  simp only [total_map,restrict_one q distinct]
  have nd : (Square.schedule d (max m n)).Nodup := copies_nodup ..
  rw [total_delta _ nd]
  by_cases e : digitSum x y = digitSum h u
  · rw [← e]
    by_cases eq : x = h
    · subst x
      have hu := (sum_cancel h y u).mp e
      simp [tag_match,hu]
    · simp [tag_match,eq]
  · have ne : ¬(x = h ∧ y = u) := by rintro ⟨rfl,rfl⟩; contradiction
    simp [e,ne]

end ThinMatmul.Interpolate
