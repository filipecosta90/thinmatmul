import ThinMatmul.GroupedRectParallel
import ThinMatmul.GroupedRectCrop

/-! A linear implementation of every recipe with a distinct wire
enumeration. Dense maps suffice for existence and for product counts.
An efficient joint evaluator can replace the first map independently. -/
namespace ThinMatmul.GroupedRect
open Lean.Grind Transpose FiniteFormula MultiTensor OuterBlocks
universe w
variable {K : Type w} [CommRing K] {a b k u v g : Nat} {A Q : Type}
  [DecidableEq A] [DecidableEq Q]

namespace Recipe
variable (F : Recipe K a b k A Q) (nd : F.wires.entries.Nodup)
  (J : Network K (Grid u v × Grid a b) (Grid u v × A))
  (ok : ∀ x i z, J.eval x (i,z) =
    ScanCircuit.dot (grid a b).entries F.first z (fun t => x (i,t)))

def vectors : F.Networks u v where
  first := J
  right := Dense.network (grid b k) F.wires grid_nd nd F.right
  decode := Dense.network F.wires (grid a k) nd grid_nd F.decode
  first_ok := ok
  right_ok := Dense.correct _ _ _ _ _
  decode_ok := Dense.correct _ _ _ _ _

omit [DecidableEq A] in
theorem vector_cost :
    (F.vectors nd J ok).right.cost + (F.vectors nd J ok).decode.cost =
      (b*k + 3*(b*k)*F.wires.size) + (F.wires.size + 3*F.wires.size*(a*k)) := by
  simp only [vectors,Dense.cost,grid_size]

def dense (u v : Nat) : F.Networks u v :=
  F.vectors nd (repeatNetwork (grid u v) grid_nd
    (Dense.network (grid a b) F.pool grid_nd F.distinct F.first))
    (by intro x i z; rw [repeat_eval,Dense.correct]; rfl)

theorem dense_first (u v : Nat) :
    (F.dense nd u v).first.cost = u*v*(a*b + 3*(a*b)*F.pool.size) := by
  simp only [dense,vectors,repeat_cost,Dense.cost,grid_size]

end Recipe

/-- A rectangular rank formula with a short first list always gives a
grouped block program. The product budget needs no cost assumption on
the three linear networks. -/
theorem from_list (r : Rank (matrix K a b k)) (short : FirstList r g)
    (both : 0 < min u v) :
    letI := r.eq
    ∃ (F : Recipe K a b k (Fin g) (Listed r)) (G : F.Networks u v)
      (m : Nat) (P : Panel.Plan u v m) (D : Panel.Fast K P) (hm : 0 < m),
      F.Correct ∧ F.pool.size = g ∧ F.wires.size = r.terms ∧ D.Valid ∧
      m^262144 ≤ min u v ∧ min u v < (m+1)^262144 ∧
      F.products P * (m*m) ≤ (g*m + r.terms) * (u*v*(m+15)) ∧
      ∀ (N M L : Nat) (rows : N ≤ a*u) (_ : M ≤ b*v) (width : L ≤ k)
        (x : Grid N M → K) (y : Grid M L → K) o,
        F.crop G D hm (Nat.lt_of_lt_of_le both (Nat.min_le_left ..)) rows width x y o =
          ScanCircuit.sumOn (List.finRange M) (fun j => x (o.1,j)*y (j,o.2)) := by
  letI := r.eq
  obtain ⟨F,ok,pool,wires,nd⟩ := from_rank r short
  let G := F.dense nd u v
  obtain ⟨m,hm,P,D,valid,under,over,_,groups,price,_⟩ := F.grouping G ok both
  refine ⟨F,G,m,P,D,hm,ok,pool,wires,valid,under,over,?_,?_⟩
  · rw [pool,wires] at groups
    rw [Recipe.products,Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul groups price
  · exact fun _ _ _ rows inner width x y => F.crop_correct G D hm _ rows width x y valid ok inner

end ThinMatmul.GroupedRect
