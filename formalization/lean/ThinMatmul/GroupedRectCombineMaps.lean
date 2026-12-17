import ThinMatmul.GroupedRectCombine

/-! Compute the ordinary outer maps on each block coordinate.
The simultaneous first network sees all arrays at once. -/
namespace ThinMatmul.GroupedRect.Combine
open Lean.Grind ScanCircuit MultiTensor IntegralList GroupedCopies
open FiniteFormula OuterBlocks Transpose PacketRecovery
universe w
variable {K : Type w} [CommRing K] {a b k x y z d r e u v : Nat}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Block d x y))

variable (F : ListForm K (Target d x y z) r e) (σ : Sub K d x y z a b k)

structure Batch (u v : Nat) where
  first : Network K (Grid u v × Block d x y) (Grid u v × Keys d x y e)
  right : Network K (Block d y z) (Fin r)
  decode : Network K (Fin r) (Block d x z)
  first_ok : ∀ X p q, first.eval X (p,q) =
    sumOn (blocks d x y).entries (fun j => F.row q j * X (p,j))
  right_ok : ∀ Y w, right.eval Y w =
    sumOn (blocks d y z).entries (fun j => F.right w j * Y j)
  decode_ok : ∀ Z o, decode.eval Z o =
    sumOn (List.finRange r) (fun w => F.output w o * Z w)

structure Substitute where
  left : Network K (Grid a b) (Block d x y)
  right : Network K (Grid b k) (Block d y z)
  out : Network K (Block d x z) (Grid a k)
  left_ok : ∀ X j, left.eval X j =
    sumOn (grid a b).entries (fun i => σ.maps.left i j * X i)
  right_ok : ∀ Y j, right.eval Y j =
    sumOn (grid b k).entries (fun i => σ.maps.right i j * Y i)
  out_ok : ∀ Z o, out.eval Z o =
    sumOn (blocks d x z).entries (fun j => σ.maps.out o j * Z j)

theorem commute {I J : Type} (p : List I) (q : List J) (g : I → J → K) (f : J → K)
    (X : I → K) :
    sumOn q (fun j => f j * sumOn p (fun i => g i j * X i)) =
      sumOn p (fun i => sumOn q (fun j => g i j * f j) * X i) := by
  simp only [mul_sum,sum_mul]
  rw [packet_swap]
  apply congr_sum
  intro i _
  exact congr_sum _ (fun _ _ => by grind)

variable (B : Batch F u v) (S : Substitute σ)

def networks : (recipe F σ).Networks u v where
  first := Link.link (repeatNetwork (grid u v) grid_nd S.left) B.first
  right := Link.link S.right B.right
  decode := Link.link B.decode S.out
  first_ok := by
    intro X p q
    rw [Link.eval,B.first_ok]
    simp only [repeat_eval,S.left_ok]
    exact commute (grid a b).entries (blocks d x y).entries σ.maps.left (F.row q) (slice p X)
  right_ok := by
    intro Y w
    rw [Link.eval,B.right_ok]
    simp only [S.right_ok]
    exact commute (grid b k).entries (blocks d y z).entries σ.maps.right (F.right w) Y
  decode_ok := by
    intro Z o
    rw [Link.eval,S.out_ok]
    simp only [B.decode_ok,mul_sum]
    rw [packet_swap]
    unfold ScanCircuit.dot
    simp only [recipe,Schedule.fin,sum_mul,Semiring.mul_assoc]

theorem cost :
    (networks F σ B S).first.cost = (u*v)*S.left.cost + B.first.cost ∧
    (networks F σ B S).right.cost = S.right.cost + B.right.cost ∧
    (networks F σ B S).decode.cost = B.decode.cost + S.out.cost := by
  simp only [networks,Link.cost,repeat_cost,grid_size,true_and]

end ThinMatmul.GroupedRect.Combine
