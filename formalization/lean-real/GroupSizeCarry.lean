import GroupSizeChain
import IntegralBody
import ThinMatmul.PopulationHistoryBounds

/-!
# Passive roots and staged columns inside a group

Isolating the loan removes only the incomplete last digit of each
incident dot. The same array accommodates the tag and convolution
coordinates, even with the entire unused set of roots carried along.
-/
namespace ThinMatmul.GroupSize
open MultiState (Split Shape schedule)
open PackedBranch (config Dots Shapes times)
open PackedFourier (portion leftover)
open PackedDigit (cross cross_length)
open PackedHistory (Batch)
open SingleRun (radix out price columns)
open IntegralAlgebra
noncomputable section
variable {s t r n : ℕ} {F : Shapes t} {E : Shapes r}

/-- The two dots visible on the selected leg, followed by its polynomial digits. -/
def extent (a : Fin 3) (p : Shape) := if a = 0 then p.x else if a = 1 then p.y else p.z
abbrev rows (a : Fin 3) (I : ℕ) (V : Dots) (F : Shapes t) :=
  schedule I (V (a+2)) (V (a+1)) (extent a ∘ F)

theorem split_length (π : Split s t r) (I u v x y : ℕ) (f : Shape → ℕ)
    (F : Shapes t) (E : Shapes r) :
    (cross (schedule I u v (f ∘ F)) (schedule 1 x y (f ∘ E))).length =
      (schedule I (x*u) (y*v) (f ∘ π.join F E)).length := by
  simp only [schedule,cross_length,List.length_finRange,BatchRestriction.axes_length,
    π.factor_prod,Nat.one_mul]
  ac_rfl

theorem crop_length (I : ℕ) {u v x y : ℕ} (h : u ≤ x) (g : v ≤ y) (f : Fin s → ℕ) :
    (schedule I u v f).length ≤ (schedule I x y f).length := by
  simp only [schedule,cross_length,List.length_finRange]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h (Nat.mul_le_mul_right _ g))

theorem portion_eq (K : Type) [Lean.Grind.CommRing K] (π : Split s t r)
    (I : ℕ) (A D : Dots) (F : Shapes t) (E : Shapes r) :
    let q := portion K I A D F E
    let G := config I (times D A) (π.join F E)
    q.xs.length = (xs G).length ∧ q.ys.length = (ys G).length ∧
      q.zs.length = (zs G).length :=
  ⟨split_length π I (A 2) (A 1) (D 2) (D 1) Shape.x F E,
    split_length π I (A 0) (A 2) (D 0) (D 2) Shape.y F E,
    split_length π I (A 1) (A 0) (D 1) (D 0) Shape.z F E⟩

theorem portion_le (K : Type) [Lean.Grind.CommRing K] (π : Split s t r)
    (I : ℕ) (V A : Dots) (F : Shapes t) (E : Shapes r) :
    let q := portion K I A (leftover V A) F E
    let G := config I V (π.join F E)
    q.xs.length ≤ (xs G).length ∧ q.ys.length ≤ (ys G).length ∧
      q.zs.length ≤ (zs G).length := by
  have h (i : Fin 3) : times (leftover V A) A i ≤ V i := Nat.div_mul_le_self ..
  obtain ⟨x,y,z⟩ := portion_eq K π I A (leftover V A) F E
  exact ⟨x.trans_le (crop_length I (h 2) (h 1) _),y.trans_le (crop_length I (h 0) (h 2) _),
    z.trans_le (crop_length I (h 1) (h 0) _)⟩

theorem allocation (n : ℕ) (l : List Batch) :
    (Body.wiresOf (radix n) l (PackedReserve.reserve n (out n l))
      (columns (radix n) l)).length = price n l := by
  rw [Body.wiresOf,cross_length,PackedRestriction.tags_length,PackedRestriction.wire_count]
  rfl

/-- The exact list lengths at an arbitrary stage of the column transform.
The auxiliary list may be the padded Fourier wires, the input convolution
addresses, or a mixed list of coordinates during a partial transform. -/
theorem local_le {X : Type} {q : ℕ} (I u v : ℕ) (f : Fin t → ℕ)
    (aux : List X) (hq : aux.length ≤ q) :
    (cross (schedule (I / q) u v f) aux).length ≤ (schedule I u v f).length := by
  rw [cross_length,schedule,schedule,cross_length,cross_length (List.finRange I),
    List.length_finRange,List.length_finRange,Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hq).trans (Nat.div_mul_le_self ..))

theorem carry_le {X : Type} {q : ℕ} (π : Split s t r) (I : ℕ) (V A : Dots)
    (F : Shapes t) (E : Shapes r) (a : Fin 3) (aux : List X) (hq : aux.length ≤ q) :
    (cross (cross (rows a (I / q) A F) aux) (rows a 1 (leftover V A) E)).length ≤
      (rows a I V (π.join F E)).length := by
  have h (i : Fin 3) : times (leftover V A) A i ≤ V i := Nat.div_mul_le_self ..
  rw [cross_length]
  refine (Nat.mul_le_mul_right _ (local_le I _ _ _ aux hq)).trans ?_
  rw [← cross_length]
  exact (split_length π _ _ _ _ _ _ F E).trans_le (crop_length I (h (a+2)) (h (a+1)) _)

def stage (n : ℕ) (l : List Batch) (a : Fin 3) :=
  cross (PackedRestriction.tags (radix n) l)
    (PackedRestriction.positions (columns (radix n) l) (SingleRun.left n l) (SingleRun.right n l) a)

theorem stage_price (n : ℕ) (l : List Batch) (a : Fin 3) : (stage n l a).length ≤ price n l := by
  have h := Body.addresses (SingleRun.positive n l)
    (show PackedReserve.Within (columns (radix n) l)
      (PackedRestriction.plus (SingleRun.left n l) (SingleRun.right n l))
      (PackedReserve.reserve n (out n l)) from fun _ _ _ => Nat.le_add_right _ _) a
  rw [stage,cross_length,PackedRestriction.tags_length]
  exact Nat.mul_le_mul_left _ h

theorem staged_le (π : Split s t r) (I : ℕ) (V A : Dots) (F : Shapes t) (E : Shapes r)
    (n : ℕ) (l : List Batch) (a : Fin 3) :
    (cross (cross (rows a (I / price n l) A F) (stage n l a))
      (rows a 1 (leftover V A) E)).length ≤ (rows a I V (π.join F E)).length :=
  carry_le π I V A F E a _ (stage_price n l a)

end
end ThinMatmul.GroupSize
