import ThinMatmul.CoordinateBatchWeighted

/-!
# Projection of a simultaneous list to integer networks

Each algebra gate is expanded using the given coordinates. The decoder
uses the transpose twice, with a weighted read for each pair of basis
indices. The first map still sees all u v arrays together.

The costs below count arithmetic gates. In particular, each fixed
integer scaling counts as one multiplication.
-/
namespace ThinMatmul.CoordinateBatch
open Lean.Grind Transpose ScanCircuit GroupedRect GroupedRect.Combine
open IntegralList GroupedCopies FiniteFormula Copies
universe w
variable {A : Type w} [CommRing A] {d x y z r e u v a : Nat}

private theorem bound {c m : Nat} (ha : 0 < a) :
    (c+m)*(10*a^2)+2*(r*(a*a)*(2*a))+r*(a*a) ≤ (c+r+m)*(20*a^3) := by
  have p := Nat.pow_le_pow_right ha (by decide : 2 ≤ 3)
  have l : (c+m)*(10*a^2) ≤ 10*((c+m)*a^3) := by
    rw [Nat.mul_left_comm (c+m)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ p)
  have q : r*(a*a) ≤ r*a^3 := by rw [← Nat.pow_two]; exact Nat.mul_le_mul_left _ p
  have h : 2*(r*(a*a)*(2*a)) = 4*(r*a^3) := by
    rw [show 4=2*2 from rfl,Nat.pow_succ,Nat.pow_two]
    ac_rfl
  rw [Nat.mul_left_comm (c+r+m),Nat.add_mul _ _ (a^3),Nat.add_mul _ _ (a^3)]
  rw [Nat.add_mul _ _ (a^3)] at l
  omega

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

variable {F : ListForm A (Target d x y z) r e}
  (D : Coordinates Int A a) (B : Batch F u v)

theorem entry (j : Fin r) (o : Combine.Block d x z) :
    B.decode.eval (basis j) o = F.output j o := by
  rw [B.decode_ok]
  have h := pairing_basis (Schedule.fin r) (List.nodup_finRange _) j (fun t => F.output t o)
  rw [pairing_swap] at h
  exact h

theorem decode_map :
    ∃ N : Network Int (Fin (r*(a*a))) (Combine.Block d x z),
      N.cost ≤ (B.decode.cost+r+d*(x*z))*(20*a^3) ∧
      ∀ X o, N.eval X o = sumOn (List.finRange (r*(a*a))) (fun j =>
        (F.project D).output j o * X j) := by
  have hp := Nat.mul_pos D.pos D.pos
  let p (w : Fin (r*(a*a))) := major hp w
  let i (w : Fin (r*(a*a))) := major D.pos (minor hp w)
  let j (w : Fin (r*(a*a))) := minor D.pos (minor hp w)
  let c (w : Fin (r*(a*a))) := D.base (i w) * D.base (j w)
  let s (w : Fin (r*(a*a))) := ListForm.factor D (i w) (F.choose (p w))
  obtain ⟨N,h,ok⟩ := decode D B.decode p c s
  refine ⟨N,?_,?_⟩
  · have eq : B.decode.outputs.size = (blocks d x z).size :=
      ((List.perm_ext_iff_of_nodup B.decode.outDistinct blocks_nd).mpr
        (fun i => ⟨fun _ => (blocks d x z).covers i,fun _ => B.decode.outputs.covers i⟩)).length_eq
    rw [eq,blocks,Schedule.size_pair,Schedule.size_fin,grid_size] at h
    exact Nat.le_trans h (bound D.pos)
  · intro X o
    rw [ok]
    apply MultiTensor.congr_sum
    intro w _
    rw [entry B,CommSemiring.mul_comm (c w)]
    rfl

theorem projection :
    ∃ E : Batch (F.project D) u v,
      E.first.cost ≤ B.first.cost*(10*a^2) ∧
      E.right.cost ≤ B.right.cost*(10*a^2) ∧
      E.decode.cost ≤ (B.decode.cost+r+d*(x*z))*(20*a^3) := by
  obtain ⟨P,hp,p⟩ := first_map D B
  obtain ⟨Q,hq,q⟩ := right_map D B
  obtain ⟨R,hr,r⟩ := decode_map D B
  exact ⟨⟨P,Q,R,p,q,r⟩,hp,hq,hr⟩

noncomputable def project : Batch (F.project D) u v := Classical.choose (projection D B)

theorem bounds :
    (project D B).first.cost ≤ B.first.cost*(10*a^2) ∧
    (project D B).right.cost ≤ B.right.cost*(10*a^2) ∧
    (project D B).decode.cost ≤ (B.decode.cost+r+d*(x*z))*(20*a^3) :=
  Classical.choose_spec (projection D B)

end ThinMatmul.CoordinateBatch
