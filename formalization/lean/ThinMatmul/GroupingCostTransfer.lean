import ThinMatmul.GroupingCostPanels

/-!
# The finite one-step transfer estimate

Two outer floors, the short list, grouping, both panel dimensions
and two target ceilings contribute explicit errors. The final work
and product budgets use 13 + 3φ bits of overhead. No quantity in
the estimate depends on the outer width.
-/
namespace ThinMatmul.GroupingCost
open ThreeSteps (Size Fits)
variable {T E A C D Z g x y a b : Nat}

theorem Close.relax (h : Close T E x y) (e : E ≤ A) : Close T A x y :=
  Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.add_le_add_left e _))

theorem error_bound (pos : 0 < D) (e : E ≤ D) (z : Z ≤ D) :
    join E (join Z 3) ≤ 15*(D*D) := by
  have prod := Nat.mul_le_mul e z
  have big := Nat.le_mul_of_pos_right D pos
  unfold join
  grind

theorem overhead (pos : 0 < D) (small : E ≤ 15*(D*D)) (first : A ≤ D) (panel : C ≤ D) :
    16*(A+1+(1+(E+1))*C) ≤ 8192*(D*D*D) ∧
    join (join (E+1) 15) 15 ≤ 8192*(D*D*D) := by
  have h := Nat.le_mul_of_pos_right D pos
  have k := Nat.le_mul_of_pos_right (D*D) pos
  have product := Nat.mul_le_mul small panel
  unfold join
  grind

theorem power_overhead {φ : Nat} (small : E ≤ 15*(2^φ*2^φ)) (first : A ≤ 2^φ)
    (panel : C ≤ 2^φ) :
    16*(A+1+(1+(E+1))*C) ≤ 2^(13+3*φ) ∧
    join (join (E+1) 15) 15 ≤ 2^(13+3*φ) := by
  rw [show 3*φ = φ+φ+φ by omega,Nat.pow_add,Nat.pow_add,Nat.pow_add]
  exact overhead (Nat.two_pow_pos _) small first panel

theorem side_pad {u v N M : Nat} (pos : 0 < T)
    (ha : 0 < a) (hb : 0 < b) (left : a*T ≤ N) (right : b*T ≤ M)
    (eu : u = (N+a-1)/a) (ev : v = (M+b-1)/b)
    (round : Close T 3 (N*M) x) :
    N ≤ a*u ∧ M ≤ b*v ∧ Close T 15 (a*b*(u*v)) x := by
  subst u; subst v
  exact ⟨(round_up ha left).1,(round_up hb right).1,
    (two_sides ha hb pos left right).trans round pos⟩

/-- H₁,H₂ are the outer floors. X,Y are the two copy dimensions.
N,M are the target sides, already rounded up to integers. The
parameter s.area is their reference area before rounding. -/
theorem one_step {s : Size} {φ saving H₁ H₂ X Y I N M u v R m p F r z U W P : Nat}
    (left : 2^saving ≤ H₁) (right : 2^saving ≤ H₂)
    (copies : Close (2^saving) Z I ((H₁+1)*(H₂+1)))
    (list : Close (2^saving) E g (I*(X*Y)))
    (e : E ≤ 2^φ) (scale : Z ≤ 2^φ)
    (size₁ : a = H₁*X) (size₂ : b = H₂*Y) (ha : 0 < a) (hb : 0 < b)
    (lo₁ : a*2^saving ≤ N) (lo₂ : b*2^saving ≤ M)
    (eu : u = (N+a-1)/a) (ev : v = (M+b-1)/b)
    (round : Close (2^saving) 3 (N*M) s.area)
    (terms : R*2^saving ≤ a*b*m) (groups : p*m ≤ g*m + R)
    (wide : 2^saving ≤ m) (small : m*m ≤ min u v)
    (first : F ≤ a*b*(u*v)*A) (other : r+z ≤ a*b*m)
    (panel : U ≤ C*u*v) (prod : P*m ≤ u*v*(m+15))
    (cost : W ≤ F + v*r + p*U + u*z)
    (firstLimit : A ≤ 2^φ) (panelLimit : C ≤ 2^φ) :
    N ≤ a*u ∧ M ≤ b*v ∧ Fits s (13+3*φ) saving W (p*P) := by
  have pos := Nat.two_pow_pos saving
  have bound := power_overhead (error_bound (Nat.two_pow_pos φ) e scale) firstLimit panelLimit
  have forms : Close (2^saving) (join E (join Z 3)) g (a*b) := by
    rw [size₁,size₂]
    exact outer_floors pos left right copies list
  obtain ⟨l,r',pad⟩ := side_pad pos ha hb lo₁ lo₂ eu ev round
  exact ⟨l,r',transfer forms terms groups wide small first other panel prod cost pad
    bound.1 bound.2⟩

end ThinMatmul.GroupingCost
