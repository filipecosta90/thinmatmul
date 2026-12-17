import ThinMatmul.CoordinateBatchMachine

/-! # First and right maps of the projected batch
Lift each network only once. All new output rows are free reads,
including the repeated coordinates on the right. -/
namespace ThinMatmul.CoordinateBatch
open Lean.Grind Transpose ScanCircuit GroupedRect GroupedRect.Combine
open IntegralList GroupedCopies FiniteFormula Copies
universe w
variable {A : Type w} [CommRing A] {d x y z r e u v a : Nat}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

variable {F : ListForm A (Target d x y z) r e}
  (D : Coordinates Int A a) (B : Batch F u v)

theorem index_one : D.coord D.index 1 = 1 := by
  have h := input_coord D D.index 1
  rw [D.retract,Int.mul_one] at h
  exact h.symm

theorem access (F : ListForm A (Target d x y z) r e) (k : Keys d x y (e*a)) :
    ∃ (j : Keys d x y e) (i : Fin a), ∀ p,
      D.coord i (F.row j p) = (F.project D).row k p := by
  cases k with
  | inl t =>
    refine ⟨.inl t,D.index,fun p => ?_⟩
    erw [F.project_row D]
    simp only [ListForm.factor,ListForm.first,index_one,Int.one_mul]
    rfl
  | inr t => exact ⟨.inr (major D.pos t),minor D.pos t,fun _ => rfl⟩

theorem first_map :
    ∃ N : Network Int (Grid u v × Combine.Block d x y) (Grid u v × Keys d x y (e*a)),
      N.cost ≤ B.first.cost*(10*a^2) ∧
      ∀ X p k, N.eval X (p,k) = sumOn (blocks d x y).entries
        (fun j => (F.project D).row k j * X (p,j)) := by
  let Y := fun (X : Grid u v × Combine.Block d x y → Int) (k : Grid u v × Keys d x y (e*a)) =>
    sumOn (blocks d x y).entries (fun j => (F.project D).row k.2 j * X (k.1,j))
  obtain ⟨C,h,read⟩ := lift D B.first
  have all (k : Grid u v × Keys d x y (e*a)) : C.Has (fun X => Y X k) := by
    obtain ⟨j,i,eq⟩ := access D F k.2
    obtain ⟨o,ok⟩ := read (k.1,j) i
    refine ⟨o,fun X => ?_⟩
    rw [ok]
    dsimp only [Y]
    erw [B.first_ok,D.sum]
    exact MultiTensor.congr_sum _ (fun p _ => by
      erw [Function.comp_apply,D.linear,eq])
  obtain ⟨N,cost,eval⟩ := Bank.finish ((grid u v).pair (keys d x y (e*a)))
    (Dense.distinct_pair _ _ grid_nd keys_nd) Y all
  exact ⟨N,cost ▸ h,fun X p k => congrFun (congrFun eval X) (p,k)⟩

theorem right_map :
    ∃ N : Network Int (Combine.Block d y z) (Fin (r*(a*a))),
      N.cost ≤ B.right.cost*(10*a^2) ∧
      ∀ X w, N.eval X w = sumOn (blocks d y z).entries
        (fun j => (F.project D).right w j * X j) := by
  let Y := fun (X : Combine.Block d y z → Int) (w : Fin (r*(a*a))) =>
    sumOn (blocks d y z).entries (fun j => (F.project D).right w j * X j)
  obtain ⟨C,h,read⟩ := lift D B.right
  have all (w : Fin (r*(a*a))) : C.Has (fun X => Y X w) := by
    have hp := Nat.mul_pos D.pos D.pos
    obtain ⟨o,ok⟩ := read (major hp w) (minor D.pos (minor hp w))
    refine ⟨o,fun X => ?_⟩
    rw [ok]
    dsimp only [Y]
    erw [B.right_ok,D.sum]
    exact MultiTensor.congr_sum _ (fun p _ => D.linear _ _ _)
  obtain ⟨N,cost,eval⟩ := Bank.finish (Schedule.fin (r*(a*a))) (List.nodup_finRange _) Y all
  exact ⟨N,cost ▸ h,fun X w => congrFun (congrFun eval X) w⟩

end ThinMatmul.CoordinateBatch
