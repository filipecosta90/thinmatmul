import ThinMatmul.IntegralListSquare

/-!
# Dividing the projected output over a single field

The multiplier has to be a unit. Choosing a different sign or
a different order for the linear maps has no effect on the counts.
-/
namespace ThinMatmul.IntegralList.ListForm
open Lean.Grind MultiTensor ScanCircuit Copies
universe u v
variable {T : Tensor Int} [DecidableEq T.X] {r e a : Nat}
    {K : Type u} [CommRing K] {L : Type v} [CommRing L]

def rescale (F : ListForm Int T r e) (f : Hom Int K) (c : K) : ListForm K T r e where
  extra i := f.map ∘ F.extra i
  choose := F.choose
  right w := f.map ∘ F.right w
  output w z := c * f.map (F.output w z)

theorem rescale_row (F : ListForm Int T r e) (f : Hom Int K) (c : K)
    (j : T.X ⊕ Fin e) (x : T.X) :
    (F.rescale f c).row j x = f.map (F.row j x) := by
  cases j with
  | inl i =>
    by_cases h : x = i <;> simp [h,row,f.one,f.zero]
  | inr i => rfl

theorem cancel (F : ListForm Int T r e) (f : Hom Int K) (m : Int) (c : K)
    (unit : c*f.map m = 1) (ok : F.multiple id m) :
    (F.rescale f c).multiple f.map 1 := by
  intro x hx y hy z hz
  have eq := congrArg (fun a => c * f.map a) (ok x hx y hy z hz)
  change c * f.map (F.coeff x y z) = c * f.map (m*T.coeff x y z) at eq
  rw [f.mul,← Semiring.mul_assoc,unit,Semiring.one_mul,coeff,f.sum,← sumOn_mul] at eq
  rw [Int.one_mul]
  refine Eq.trans ?_ eq
  apply congrArg (sumOn _)
  funext w
  change c * f.map (F.output w z) *
    ((F.rescale f c).row (F.choose w) x * f.map (F.right w y)) = _
  rw [rescale_row,Semiring.mul_assoc,Function.comp_apply,f.mul,f.mul]

theorem shortcut {K : Type u} [Field K] (F : ListForm L T r e) (D : Coordinates Int L a) (f : Hom Int K)
    (m : Int) (ne : f.map m ≠ 0) (ok : F.multiple D.embed m) :
    ∃ G : ListForm K T (r*(a*a)) (e*a), G.multiple f.map 1 := by
  exact ⟨_,(F.project D).cancel f m (f.map m)⁻¹ (Field.inv_mul_cancel ne) (F.projection D ok)⟩

end ThinMatmul.IntegralList.ListForm
