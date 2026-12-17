import TiltPlain
import TiltSupply

/-! Specialized stage runners never evaluate the real labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real Filter
variable {A C D ρ δ x y z H S E w : ℝ} {M q n u v L m d r t : ℕ}


variable {h a b width : ℕ}
def addFlat (j : Flat.Aspect n t) (p : Output h width d) (r : Realized n q L (Grid.point n j.val) (catalogCost L (Flat.scaleCost L)))
    (a b u v : ℕ)
    (good : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<width ∧
      a ≤ h*r.F.x*u ∧ b ≤ width*r.F.y*v) : Output a b (d+1) :=
  let B := r.batch u v good.1
  let hk := r.valid.fits.nonempty
  ⟨p.k*r.F.k,Nat.mul_pos p.pos hk,
    .stage p.plan r.F.list B.val r.valid.valid B.property.1 B.property.2.1 B.property.2.2.1
      r.valid.fits.copies (hk.trans_le (le_min_iff.mp r.valid.fits.fits).1) hk
      good.2.1 good.2.2.1 good.2.2.2.2.2.1 good.2.2.2.2.2.2
      good.2.2.2.1 good.2.2.2.2.1 p.pos⟩


def plainStep (j : Flat.Aspect n t) (get : Reader n L (Grid.point n j.val) (catalogCost L (Flat.scaleCost L))) (t : Runtime d) : Runtime (d+1) :=
  fun a b xs => match xs with
  | [] => none
  | (q,u,v,h,width)::rest =>
    if large : Φ n ≤ q then
      let r := get q large
      if good : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<width ∧ a ≤ h*r.F.x*u ∧ b ≤ width*r.F.y*v then
        (t h width rest).map (fun p => addFlat j p r a b u v good)
      else none
    else none

def addOuter (j : Flat.Aspect n t) (p : Output h width d) (r : Tilting n q M L (Grid.point n j.val) (Flat.Tilt.cost L))
    (a b u v : ℕ)
    (good : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<width ∧
      a ≤ h*r.F.x*u ∧ b ≤ width*r.F.y*v) : Output a b (d+1) :=
  let B := r.batch u v good.1
  let hk := r.valid.fits.nonempty
  ⟨p.k*r.F.k,Nat.mul_pos p.pos hk,
    .stage p.plan r.F.list B.val r.valid.valid B.property.1 B.property.2.1 B.property.2.2.1
      r.valid.fits.copies (hk.trans_le (le_min_iff.mp r.valid.fits.fits).1) hk
      good.2.1 good.2.2.1 good.2.2.2.2.2.1 good.2.2.2.2.2.2
      good.2.2.2.1 good.2.2.2.2.1 p.pos⟩


def outerStep (j : Flat.Aspect n t) (get : Lookup n M L (Grid.point n j.val) (Flat.Tilt.cost L)) (t : Runtime d) : Runtime (d+1) :=
  fun a b xs => match xs with
  | [] => none
  | (q,u,v,h,width)::rest =>
    if large : Φ n ≤ q then
      let r := get q large
      if good : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<width ∧ a ≤ h*r.F.x*u ∧ b ≤ width*r.F.y*v then
        (t h width rest).map (fun p => addOuter j p r a b u v good)
      else none
    else none


theorem plain_eq (j : Flat.Aspect n t)
    (get : Reader n L (Grid.point n j.val) (catalogCost L (Flat.scaleCost L))) (tail : Runtime d) :
    plainStep j get tail = extend get tail := rfl

theorem outer_eq (j : Flat.Aspect n t)
    (get : Lookup n M L (Grid.point n j.val) (Flat.Tilt.cost L)) (tail : Runtime d) :
    outerStep j get tail = run get tail := rfl

end ThinMatmul.Cascade.Compile.Guarded.First
