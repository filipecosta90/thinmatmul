import ThinMatmul.ThreeSteps

/-!
# Rectangular rounding in the transfer estimate

Use a common integer denominator T for relative errors. The numerator
can exceed T. In particular the rounding rules below apply also to the
smallest instances where the short-list bound is larger than the area.
-/
namespace ThinMatmul.GroupingCost
variable {T e f x y z a b u v N M : Nat}

def Close (T e x y : Nat) := x*T ≤ y*(T+e)

def join (e f : Nat) := e+f+e*f

namespace Close

theorem weaken (h : Close T e x y) (h' : f ≤ T) : Close f e x y := by
  by_cases k : x ≤ y
  · exact Nat.mul_le_mul k (Nat.le_add_right ..)
  · have d := Nat.mul_le_mul_left (x-y) h'
    rw [Nat.sub_mul,Nat.sub_mul] at d
    unfold Close at *
    rw [Nat.mul_add] at *
    have := Nat.mul_le_mul_right f (Nat.le_of_not_ge k)
    omega

theorem trans (h : Close T e x y) (g : Close T f y z) (pos : 0 < T) :
    Close T (join e f) x z := by
  have a := Nat.mul_le_mul_right T h
  have b := Nat.mul_le_mul_right (T+e) g
  have c := Nat.mul_le_mul_left (z*(e*f)) (show 1 ≤ T from pos)
  unfold Close join
  apply Nat.le_of_mul_le_mul_right _ pos
  grind

theorem scale (h : Close T e x y) (a : Nat) : Close T e (x*a) (y*a) := by
  unfold Close at *
  rw [Nat.mul_right_comm, Nat.mul_right_comm y]
  exact Nat.mul_le_mul_right _ h

theorem mul (h : Close T e x y) (g : Close T f a b) (pos : 0 < T) :
    Close T (join e f) (x*a) (y*b) := by
  refine (h.scale a).trans ?_ pos
  rw [Nat.mul_comm y,Nat.mul_comm y]
  exact g.scale y

theorem rough (h : Close T e x y) (pos : 0 < T) : x ≤ y*(1+e) := by
  apply Nat.le_of_mul_le_mul_right _ pos
  apply Nat.le_trans h
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pos) _)

theorem lower (h : Close T e x y) (k : z ≤ x) : Close T e z y :=
  Nat.le_trans (Nat.mul_le_mul_right T k) h

theorem raise (h : Close T e x y) (k : y ≤ z) : Close T e x z :=
  Nat.le_trans h (Nat.mul_le_mul_right _ k)

end Close

theorem floor_side (h : T ≤ a) : Close T 1 (a+1) a := by
  unfold Close
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add_left h _

theorem round_up (ha : 0 < a) (size : a*T ≤ N) :
    N ≤ a*((N+a-1)/a) ∧ Close T 1 (a*((N+a-1)/a)) N := by
  have room := Nat.div_add_mod (N+a-1) a
  have rem := Nat.mod_lt (N+a-1) ha
  have hit : a*((N+a-1)/a) ≤ N+a := by omega
  refine ⟨by omega,?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_right T hit)
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add_left size _

theorem two_sides (ha : 0 < a) (hb : 0 < b) (pos : 0 < T)
    (left : a*T ≤ N) (right : b*T ≤ M) :
    Close T 3 (a*b*(((N+a-1)/a)*((M+b-1)/b))) (N*M) := by
  rw [Nat.mul_mul_mul_comm]
  exact (round_up ha left).2.mul (round_up hb right).2 pos

theorem outer_floors {I C D g E Z : Nat} (pos : 0 < T) (left : T ≤ a) (right : T ≤ b)
    (copies : Close T Z I ((a+1)*(b+1))) (list : Close T E g (I*(C*D))) :
    Close T (join E (join Z 3)) g ((a*C)*(b*D)) := by
  rw [Nat.mul_mul_mul_comm]
  exact list.trans ((copies.trans ((floor_side left).mul (floor_side right) pos) pos).scale _) pos

end ThinMatmul.GroupingCost
