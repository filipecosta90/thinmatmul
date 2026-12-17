import ThinMatmul.LayerCrop

/-!
# The three concrete transforms of an interpolation batch

A reserved word j identifies a copy. It supplies the tag, the held
word of either reader, and an arbitrary input layout. In particular,
several copies can read the same data. Every component power acts on
one coordinate of the other word and leaves j untouched.
-/
namespace ThinMatmul.Layer.Power
open Lean.Grind ThinMatmul.Panel ThinMatmul.DisjointRecovery ThinMatmul.Interpolate
open ThinMatmul.PackedDigit
universe u
variable {K : Type u} [Field K] {P d m n h N : Nat}

def castWord (fit : m ≤ P) (x : Word d (Fin m)) : Word d (Fin P) :=
  fun i => (x i).castLE fit

theorem cast_injective (fit : m ≤ P) : Function.Injective (castWord (d := d) fit) := by
  intro x y e
  exact funext fun i => Fin.ext (congrArg (@Fin.val P) (congrFun e i))

variable (tag : Word d (Fin h) → Triple) (key : Word d (Fin h) → Word d (Fin m))

def heldCrop (hn : 0 < n) (read : Word d (Fin h) → Word d (Fin m) → Fin N) :
    Crop d h m (m+n-1) N :=
  ⟨fun _ => castWord (by omega), fun _ => cast_injective _,
   fun j x => decide (heldTag x = (tag j).1), read⟩

def firstCrop (hm : 0 < m) (read : Word d (Fin h) → Word d (Fin n) → Fin N) :
    Crop d h n (m+n-1) N :=
  ⟨fun _ => castWord (by omega), fun _ => cast_injective _,
   fun j y => decide (firstTag (key j) y = (tag j).2.1), read⟩

def secondCrop (read : Word d (Fin h) → Word d (Fin n) → Fin N) :
    Crop d h n (m+n-1) N :=
  ⟨fun j => digitSum (key j), fun j _ _ => (sum_cancel (key j) _ _).mp,
   fun j u => decide (secondTag (key j) (digitSum (key j) u) = (tag j).2.2), read⟩

variable (q : Fin (m+n-1) → K) (distinct : Function.Injective q)
    (cap : ((h+1)*(m+n-1))^d ≤ N) (v : Fin N → K) (j : Word d (Fin h))
    (w : Word d (Fin (m+n-1)))

theorem held_transform (hn : 0 < n) (read : Word d (Fin h) → Word d (Fin m) → Fin N) :
    (job (evaluation q distinct) (heldCrop tag hn read) cap).apply v
        ((outputLayout cap).put (j,w)) =
      total (indices (Schedule.fin m) d) fun x => held q (tag j,w) x * v (read j x) := by
  rw [transform]
  apply total_congr
  intro x _
  by_cases eq : heldTag x = (tag j).1
  · simp only [held,heldCrop,eq,decide_true,ite_true]
    rfl
  · simp [held,heldCrop,eq,Semiring.mul_zero,Semiring.zero_mul]

theorem first_transform (hm : 0 < m) (read : Word d (Fin h) → Word d (Fin n) → Fin N) :
    (job (evaluation q distinct) (firstCrop tag key hm read) cap).apply v
        ((outputLayout cap).put (j,w)) =
      total (indices (Schedule.fin n) d) fun y => first q (tag j,w) (key j) y * v (read j y) := by
  rw [transform]
  apply total_congr
  intro y _
  by_cases eq : firstTag (key j) y = (tag j).2.1
  · simp only [first,firstCrop,eq,decide_true,ite_true]
    rfl
  · simp [first,firstCrop,eq,Semiring.mul_zero,Semiring.zero_mul]

theorem second_transform (read : Word d (Fin h) → Word d (Fin n) → Fin N) :
    (job (interpolation q distinct) (secondCrop tag key read) cap).apply v
        ((outputLayout cap).put (j,w)) =
      total (indices (Schedule.fin n) d) fun u =>
        second q (tag j,w) (key j) u * v (read j u) := by
  rw [transform]
  apply total_congr
  intro u _
  by_cases eq : secondTag (key j) (digitSum (key j) u) = (tag j).2.2
  · simp only [second,secondCrop,eq,decide_true,ite_true]
    rfl
  · simp [second,secondCrop,eq,Semiring.mul_zero,Semiring.zero_mul]

end ThinMatmul.Layer.Power
