import ThinMatmul.GroupedRectLink
import ThinMatmul.GroupedCopies

/-! Keep the original keys of the simultaneous short list through
the outer substitution. In particular an efficient joint computation
of the extra rows can still be used after the substitution. -/
namespace ThinMatmul.GroupedRect.Combine
open Lean.Grind ScanCircuit MultiTensor IntegralList GroupedCopies
open FiniteFormula OuterBlocks
universe w
variable {K : Type w} [CommRing K] {a b k x y z d r e : Nat}

abbrev Block (d x y : Nat) := Fin d × Grid x y
abbrev Keys (d x y e : Nat) := Block d x y ⊕ Fin e
def blocks (d x y : Nat) := (Schedule.fin d).pair (grid x y)
def keys (d x y e : Nat) := (blocks d x y).either (Schedule.fin e)

theorem blocks_nd : (blocks d x y).entries.Nodup :=
  Dense.distinct_pair _ _ (List.nodup_finRange _) grid_nd

theorem keys_nd : (keys d x y e).entries.Nodup :=
  Dense.distinct_sum _ _ blocks_nd (List.nodup_finRange _)

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Block d x y))

abbrev Sub (K : Type w) [CommRing K] (d x y z a b k : Nat) :=
  Restriction (simultaneous K d x y z) (OuterBlocks.matrix K a b k)

variable (F : ListForm K (Target d x y z) r e) (σ : Sub K d x y z a b k)

def recipe : Recipe K a b k (Keys d x y e) (Fin r) where
  pool := keys d x y e
  distinct := keys_nd
  wires := Schedule.fin r
  key := F.choose
  first l i := sumOn (blocks d x y).entries (fun j => σ.maps.left i j * F.row l j)
  right w i := sumOn (blocks d y z).entries (fun j => σ.maps.right i j * F.right w j)
  decode o w := sumOn (blocks d x z).entries (fun j => σ.maps.out o j * F.output w j)

theorem key_count : (recipe F σ).pool.size = d*(x*y)+e := by
  simp [recipe,keys,blocks]

theorem correct (f : Copies.Hom Int K) (ok : F.multiple f.map 1) : (recipe F σ).Correct := by
  intro X Y o
  let R := (fromList F f ok).restrict σ
  let T := diag K (List.finRange r)
  let l (w : Fin r) := sumOn (grid a b).entries (fun i => X i * R.formula.maps.left i w)
  let t (w : Fin r) := sumOn (grid b k).entries (fun j => Y j * R.formula.maps.right j w)
  refine Eq.trans ?_ (rectangular_sum X Y o)
  refine Eq.trans ?_ (show T.form l t (R.formula.maps.out o) = _ from ?_)
  · unfold T
    erw [diag_form _ (List.nodup_finRange _)]
    apply congr_sum
    intro q _
    have left : ScanCircuit.dot (grid a b).entries (recipe F σ).first (F.choose q) X = l q :=
      congr_sum _ (fun _ _ => CommSemiring.mul_comm ..)
    have right : ScanCircuit.dot (grid b k).entries (recipe F σ).right q Y = t q :=
      congr_sum _ (fun _ _ => CommSemiring.mul_comm ..)
    erw [show (recipe F σ).key q = F.choose q from rfl,left,right]
    exact CommSemiring.mul_comm ..
  · unfold l t
    erw [Tensor.left_sum _ _ X R.formula.maps.left]
    apply congr_sum
    intro i hi
    erw [Tensor.right_sum _ _ Y R.formula.maps.right]
    exact congrArg (X i * ·) (congr_sum _ (fun j hj =>
      congrArg (Y j * ·) (R.formula.valid i hi j hj o ((grid a k).covers o))))

end ThinMatmul.GroupedRect.Combine
