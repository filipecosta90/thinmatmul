import ThinMatmul.GroupedRectCost

/-! Pad either of the two long sides and the right-hand width.
All padded entries are zero and projection is a wire restriction. -/
namespace ThinMatmul.GroupedRect.Recipe
open Lean.Grind ScanCircuit FiniteFormula
universe w
variable {K : Type w} [CommRing K] {a b k u v m N M L : Nat} {A Q : Type}
  (F : Recipe K a b k A Q) [DecidableEq A] [DecidableEq Q] (C : F.Networks u v)
  {P : Panel.Plan u v m} (D : Panel.Fast K P) (hv : 0 < m) (hu : 0 < u)
  (left : N ≤ a*u) (width : L ≤ k) (X : Grid N M → K) (Y : Grid M L → K)

def extend (X : Grid N M → K) (p : Grid a b) :=
  if h : p.1.val < N then
    if t : p.2.val < M then X (⟨p.1.val,h⟩,⟨p.2.val,t⟩) else 0
  else 0

def crop (o : Grid N L) :=
  F.execute C D hv (extend X) (extend Y) hu (Fin.castLE left o.1,Fin.castLE width o.2)

theorem crop_correct (valid : D.Valid) (ok : F.Correct) (inner : M ≤ b*v) (o : Grid N L) :
    F.crop C D hv hu left width X Y o =
      sumOn (List.finRange M) (fun j => X (o.1,j)*Y (j,o.2)) := by
  rw [crop,F.execute_correct C D hv _ _ valid ok]
  let f (j : Fin M) := X (o.1,j)*Y (j,o.2)
  refine Eq.trans ?_ ((Panel.total_fin (b*v)
    (fun j => if h : j < M then f ⟨j,h⟩ else 0)).trans (Panel.total_pad inner f))
  apply MultiTensor.congr_sum
  intro j _
  by_cases hj : j.val < M <;> simp [extend,hj,f,Semiring.zero_mul]

end ThinMatmul.GroupedRect.Recipe
