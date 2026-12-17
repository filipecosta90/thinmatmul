import ThinMatmul.ShortGridEntries
import ThinMatmul.GroupedBlock

/-! The finite version of the grouping estimate. Multiplication by
the panel width clears every denominator including the product error.
The same cropped program witnesses work and product bounds. -/
namespace ThinMatmul.ShortGrid
open Lean.Grind GroupedRect FiniteFormula GroupedRect.Combine IntegralList GroupedCopies
universe w
variable {K : Type w} [CommRing K] {d x y z r e h u v N M L m : Nat}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

variable (F : ListForm K (Target d x y z) r e) (B : Batch F u v)

def charge (h : Nat) :=
  u*v*(x*y*(h*h)) + B.first.cost + v*(y*z*h + B.right.cost) + u*(B.decode.cost + x*z*d)

theorem raw (fit : h*h ≤ d) (G : (trim F fit).Networks u v)
    (left : G.first.cost = u*v*(x*y*(h*h)) + B.first.cost)
    (right : G.right.cost = y*z*h + B.right.cost)
    (out : G.decode.cost ≤ B.decode.cost + x*z*d)
    {P : Panel.Plan u v m} (D : Panel.Fast K P)
    (price : P.products*m ≤ u*v*(m+15)) (work : D.work ≤ 100000000000*u*v) :
    let T := trim F fit
    let g := (h*x)*(h*y)+e
    T.products P*m*m ≤ (g*m+r)*(u*v*(m+15)) ∧
    T.work G D*m ≤ charge F B h*m + (g*m+r)*(100000000000*u*v) := by
  let T := trim F fit
  obtain ⟨pool,wires⟩ := exact_size F fit
  have groups : (T.panels m).length*m ≤ ((h*x)*(h*y)+e)*m+r :=
    Nat.le_trans (T.panel_count m) (Nat.add_le_add
      (Nat.mul_le_mul_right m (Nat.le_of_eq pool)) wires)
  constructor
  · rw [Recipe.products,Nat.mul_assoc _ m m,Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul groups price
  · have panel := Nat.mul_le_mul groups work
    have decode := Nat.mul_le_mul_right m (Nat.mul_le_mul_left u out)
    dsimp only [Recipe.work,charge]
    rw [left,right]
    simp only [T] at panel
    grind

theorem panels (f : Copies.Hom Int K) (ok : F.multiple f.map 1)
    (fit : h*h ≤ d) (both : 0 < min u v)
    (rows : N ≤ h*x*u) (inner : M ≤ h*y*v) (width : L ≤ z) :
    ∃ (p : BlockProgram K N M L) (m : Nat),
      p.Correct ∧ 0 < m ∧ m^262144 ≤ min u v ∧ min u v < (m+1)^262144 ∧
      p.formula.pool.size = (h*x)*(h*y)+e ∧ p.formula.wires.size ≤ r ∧
      p.products*m*m ≤ (((h*x)*(h*y)+e)*m+r)*(u*v*(m+15)) ∧
      p.work*m ≤ charge F B h*m + (((h*x)*(h*y)+e)*m+r)*(100000000000*u*v) := by
  obtain ⟨G,left,right,out⟩ := maps F fit B
  have valid := correct F fit f ok
  obtain ⟨m,hm,P,D,good,below,above,_,_,price,work,_⟩ := (trim F fit).grouping G valid both
  let p : BlockProgram K N M L :=
    ⟨Key h x y e,Wire F fit,inferInstance,inferInstance,h*x,h*y,1*z,u,v,m,
      trim F fit,G,P,D,hm,Nat.lt_of_lt_of_le both (Nat.min_le_left ..),rows,inner,
      by simpa only [Nat.one_mul] using width⟩
  have keys := exact_size F fit
  exact ⟨p,m,p.correct valid good,hm,below,above,keys.1,keys.2,raw F B fit G left right out D price work⟩

end ThinMatmul.ShortGrid
