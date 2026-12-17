import ThinMatmul.IntegralListCombine
import ThinMatmul.MultiPorts
import ThinMatmul.SquareShortList

/-!
# Specializing the integral short list to the square case

An integer coefficient identity suffices over every commutative ring.
The target characteristic does not affect the choice of dimensions.
-/
namespace ThinMatmul.IntegralList
open Lean.Grind MultiTensor MultiTerminal ScanCircuit Copies Transpose
attribute [local instance] Ring.intCast
universe u
variable {K : Type u} [CommRing K] {d b k r e a : Nat}
local instance : DecidableEq (copies Int d b k).X :=
  inferInstanceAs (DecidableEq (XIndex d b))

variable (F : ListForm Int (copies Int d b k) r e)
def square : Formula Int d b k r e :=
  ⟨F.extra,F.choose,F.right,fun z w => F.output w z⟩

theorem read (X : XIndex d b → Int) (q : (copies Int d b k).X ⊕ Fin e) :
    pairing (schedule d b b).entries (F.row q) X = (square F).left X q := by
  cases q with
  | inl x => exact pairing_basis (schedule d b b) (schedule_nd _ _ _) x X
  | inr l => rfl

theorem square_correct (ok : F.multiple id 1) : (square F).Correct := by
  intro X Y c i j
  let o : YIndex d b k := (c,i,j)
  let R := F.rank ok
  let C := fun w => F.output w o * ((square F).left X (F.choose w) *
    pairing (schedule d b k).entries (F.right w) Y)
  change sumOn (List.finRange r) C = _
  refine Eq.trans (get_sum (List.finRange r) C).symm ?_
  refine Eq.trans ?_ (evaluate R X Y o)
  apply congrArg (sumOn _)
  funext w
  exact congrArg (fun f => F.output _ o * (f * pairing _ (F.right _) Y))
    (read F X (F.choose ((List.finRange r).get w))).symm

def integers (K : Type u) [CommRing K] : Hom Int K :=
  ⟨fun x => (x:K), Ring.intCast_one,Ring.intCast_add,Ring.intCast_mul⟩

theorem finite (m : Margins d b k r e a) (ha : 2 ≤ a) (ok : F.multiple id 1)
    (K : Type u) [CommRing K] :
    FiniteFormula.ExistsFormula K (Nat.sqrt d*b) a :=
  m.finite ha _ ((square F).change_correct (integers K) (square_correct F ok))

end ThinMatmul.IntegralList
