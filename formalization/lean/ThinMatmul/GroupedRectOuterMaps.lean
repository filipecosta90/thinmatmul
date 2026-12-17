import ThinMatmul.GroupedRectOuter

/-! Run the outer ports independently in each block. -/
namespace ThinMatmul.GroupedRect.Combine
open Lean.Grind Transpose ScanCircuit MultiTensor OuterBlocks FiniteFormula
open Renaming (pack swap rename)
universe w
variable {K : Type w} [CommRing K] {a b k x y z d : Nat}

def duplicate (x y : Nat) (C : Network K (Grid a b) (Fin d)) :
    Network K (Grid (a*x) (b*y)) (Block d x y) :=
  rename pack (swap _ _) (repeatNetwork (grid x y) grid_nd C)

def merge (x y : Nat) (C : Network K (Fin d) (Grid a b)) :
    Network K (Block d x y) (Grid (a*x) (b*y)) :=
  rename (swap _ _) pack (repeatNetwork (grid x y) grid_nd C)

theorem duplicate_ok (C : Network K (Grid a b) (Fin d)) (F : Grid a b → Fin d → K)
    (ok : ∀ X j, C.eval X j = sumOn (grid a b).entries (fun i => F i j * X i))
    (X : Grid (a*x) (b*y) → K) (j : Block d x y) :
    (duplicate x y C).eval X j =
      sumOn (grid (a*x) (b*y)).entries (fun i => coefficient F i j * X i) := by
  rw [duplicate,Renaming.eval]
  change (repeatNetwork (grid x y) grid_nd C).eval (X ∘ pack.to) (j.2,j.1) = _
  rw [repeat_eval,ok,pack.total ((grid x y).pair (grid a b)) _
    (Dense.distinct_pair _ _ grid_nd grid_nd) grid_nd]
  rw [show ((grid x y).pair (grid a b)).entries =
    PackedDigit.cross (grid x y).entries (grid a b).entries from rfl,pair_sum]
  symm
  refine Eq.trans ?_ (pick _ grid_nd j.2 ((grid x y).covers _)
    (fun t => sumOn (grid a b).entries (fun i => F i j.1 * X (pack.to (t,i)))))
  apply congr_sum
  intro t _
  rw [mul_sum]
  apply congr_sum
  intro i _
  simp only [coefficient,pack,unpair,Copies.major_combine,Copies.minor_combine,delta]
  grind

theorem merge_ok (C : Network K (Fin d) (Grid a b)) (F : Grid a b → Fin d → K)
    (ok : ∀ Z o, C.eval Z o = sumOn (List.finRange d) (fun j => F o j * Z j))
    (Z : Block d x y → K) (o : Grid (a*x) (b*y)) :
    (merge x y C).eval Z o =
      sumOn (blocks d x y).entries (fun j => coefficient F o j * Z j) := by
  rw [merge,Renaming.eval]
  change (repeatNetwork (grid x y) grid_nd C).eval (Z ∘ (swap _ _).to)
    ((unpair o).2,(unpair o).1) = _
  rw [repeat_eval,ok,show (blocks d x y).entries =
    PackedDigit.cross (List.finRange d) (grid x y).entries from rfl,pair_sum]
  apply congr_sum
  intro j _
  simp only [coefficient,Semiring.mul_assoc,sumOn_mul]
  rw [pick _ grid_nd _ ((grid x y).covers _)]
  rfl

variable (R : Outer K a b k d) (C : Ports R)

noncomputable def substitute (x y z : Nat) : Substitute (lift R x y z) where
  left := duplicate x y C.left
  right := duplicate y z C.right
  out := merge x z C.out
  left_ok := by
    intro X j
    simp only [left_entry]
    exact duplicate_ok C.left R.maps.left C.left_ok X j
  right_ok := by
    intro Y j
    simp only [right_entry]
    exact duplicate_ok C.right R.maps.right C.right_ok Y j
  out_ok := by
    intro Z o
    simp only [out_entry]
    exact merge_ok C.out R.maps.out C.out_ok Z o

theorem substitute_cost (x y z : Nat) :
    (substitute R C x y z).left.cost = x*y*C.left.cost ∧
    (substitute R C x y z).right.cost = y*z*C.right.cost ∧
    (substitute R C x y z).out.cost = x*z*C.out.cost := by
  simp [substitute,duplicate,merge,Renaming.cost,repeat_cost]

end ThinMatmul.GroupedRect.Combine
