import ThinMatmul.CoordinateBatchHeightWeighted

/-! # First and right maps of the projected batch
Lift each network only once. All new output rows are free reads,
including the repeated coordinates on the right. -/
namespace ThinMatmul.CoordinateBatchHeight
open CoordinateBatch (access entry)
open IntegerGates (Bounded)
open Lean.Grind Transpose ScanCircuit GroupedRect GroupedRect.Combine
open IntegralList GroupedCopies FiniteFormula Copies
universe w
variable {A : Type w} [CommRing A] {d x y z r e u v a b : Nat}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

variable {F : ListForm A (Target d x y z) r e}
  (D : Coordinates Int A a) (B : Batch F u v)

variable (constants : ∀ i j k, (D.coord i (D.base j * D.base k)).natAbs ≤ 1)
    (one : ∀ i, (D.coord i 1).natAbs ≤ 1)
include constants one

theorem first_map (ok : Small D B.first.gates b) :
    ∃ N : Network Int (Grid u v × Combine.Block d x y) (Grid u v × Keys d x y (e*a)),
      Bounded N.gates (b+a) ∧ N.cost ≤ B.first.cost*(10*a^2) ∧
      ∀ X p k, N.eval X (p,k) = sumOn (blocks d x y).entries
        (fun j => (F.project D).row k j * X (p,j)) := by
  let Y := fun (X : Grid u v × Combine.Block d x y → Int) (k : Grid u v × Keys d x y (e*a)) =>
    sumOn (blocks d x y).entries (fun j => (F.project D).row k.2 j * X (k.1,j))
  obtain ⟨C,h,read⟩ := lift D B.first constants one ok
  have all (k : Grid u v × Keys d x y (e*a)) : C.Has (fun X => Y X k) := by
    obtain ⟨j,i,eq⟩ := access D F k.2
    obtain ⟨o,ok⟩ := read (k.1,j) i
    refine ⟨o,fun X => ?_⟩
    rw [ok]
    dsimp only [Y]
    erw [B.first_ok,D.sum]
    exact MultiTensor.congr_sum _ (fun p _ => by
      erw [Function.comp_apply,D.linear,eq]; rfl)
  obtain ⟨N,cost,eval,safe⟩ := MergeBatchHeight.finish ((grid u v).pair (keys d x y (e*a)))
    (Dense.distinct_pair _ _ grid_nd keys_nd) Y all (b+a) C.clean
  exact ⟨N,safe,cost ▸ h,fun X p k => congrFun (congrFun eval X) (p,k)⟩

theorem right_map (ok : Small D B.right.gates b) :
    ∃ N : Network Int (Combine.Block d y z) (Fin (r*(a*a))),
      Bounded N.gates (b+a) ∧ N.cost ≤ B.right.cost*(10*a^2) ∧
      ∀ X w, N.eval X w = sumOn (blocks d y z).entries
        (fun j => (F.project D).right w j * X j) := by
  let Y := fun (X : Combine.Block d y z → Int) (w : Fin (r*(a*a))) =>
    sumOn (blocks d y z).entries (fun j => (F.project D).right w j * X j)
  obtain ⟨C,h,read⟩ := lift D B.right constants one ok
  have all (w : Fin (r*(a*a))) : C.Has (fun X => Y X w) := by
    have hp := Nat.mul_pos D.pos D.pos
    obtain ⟨o,ok⟩ := read (major hp w) (minor D.pos (minor hp w))
    refine ⟨o,fun X => ?_⟩
    rw [ok]
    dsimp only [Y]
    erw [B.right_ok,D.sum]
    exact MultiTensor.congr_sum _ (fun p _ => D.linear _ _ _)
  obtain ⟨N,cost,eval,safe⟩ := MergeBatchHeight.finish (Schedule.fin (r*(a*a))) (List.nodup_finRange _) Y all (b+a) C.clean
  exact ⟨N,safe,cost ▸ h,fun X w => congrFun (congrFun eval X) w⟩

omit constants one in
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

theorem decode_map (ok : Small D B.decode.gates b) :
    ∃ N : Network Int (Fin (r*(a*a))) (Combine.Block d x z),
      Bounded N.gates (b+a) ∧ N.cost ≤ (B.decode.cost+r+d*(x*z))*(20*a^3) ∧
      ∀ X o, N.eval X o = sumOn (List.finRange (r*(a*a))) (fun j =>
        (F.project D).output j o * X j) := by
  have hp := Nat.mul_pos D.pos D.pos
  let p (w : Fin (r*(a*a))) := major hp w
  let i (w : Fin (r*(a*a))) := major D.pos (minor hp w)
  let j (w : Fin (r*(a*a))) := minor D.pos (minor hp w)
  let c (w : Fin (r*(a*a))) := D.base (i w) * D.base (j w)
  let s (w : Fin (r*(a*a))) := ListForm.factor D (i w) (F.choose (p w))
  have hc (w) (t) : (D.coord t (c w)).natAbs ≤ 2^b :=
    Nat.le_trans (constants t _ _) (Nat.two_pow_pos _)
  have hs (w) : (s w).natAbs ≤ 1 := by
    unfold s
    cases F.choose (p w)
    · exact one _
    · exact Nat.le_refl _
  obtain ⟨N,safe,h,eq⟩ := decode D B.decode p c s constants one ok hc hs
  refine ⟨N,safe,?_,?_⟩
  · have eq : B.decode.outputs.size = (blocks d x z).size :=
      ((List.perm_ext_iff_of_nodup B.decode.outDistinct blocks_nd).mpr
        (fun i => ⟨fun _ => (blocks d x z).covers i,fun _ => B.decode.outputs.covers i⟩)).length_eq
    rw [eq,blocks,Schedule.size_pair,Schedule.size_fin,grid_size] at h
    exact Nat.le_trans h (bound D.pos)
  · intro X o
    rw [eq]
    apply MultiTensor.congr_sum
    intro w _
    rw [entry B,CommSemiring.mul_comm (c w)]
    rfl


/-- Every scale gate in a projected batch has an explicit bound,
independently for the three legs. Multiplication by a basis element
combines at most a entries. The decoder's extra factors are signed
units or zero. -/
theorem projection {L T O : Nat} (h : Heights D B L T O) :
    ∃ E : Batch (F.project D) u v,
      IntegerGates.Heights E (L+a) (T+a) (O+a) ∧
      E.first.cost ≤ B.first.cost*(10*a^2) ∧
      E.right.cost ≤ B.right.cost*(10*a^2) ∧
      E.decode.cost ≤ (B.decode.cost+r+d*(x*z))*(20*a^3) := by
  obtain ⟨P,cp,hp,p⟩ := first_map D B constants one h.1
  obtain ⟨Q,cq,hq,q⟩ := right_map D B constants one h.2.1
  obtain ⟨R,cr,hr,r⟩ := decode_map D B constants one h.2.2
  exact ⟨⟨P,Q,R,p,q,r⟩,⟨cp,cq,cr⟩,hp,hq,hr⟩

end ThinMatmul.CoordinateBatchHeight
