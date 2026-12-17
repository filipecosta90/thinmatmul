import StraightFork

namespace ThinMatmul.BatchBuilder
open IntegerGates
open MergeBatch (entry)
open Lean.Grind ScanCircuit MultiTensor GroupedRect GroupedRect.Combine
open IntegralList GroupedCopies FiniteFormula Transpose
variable {d x y z r s e f u v : Nat}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

variable {F : ListForm Int (Target d x y z) r e} {G : ListForm Int (Target d x y z) s f}

def chooseFirst : Grid u v × Keys d x y (e+f) → (Grid u v × Keys d x y e) ⊕ (Grid u v × Keys d x y f)
  | (p,.inl q) => .inl (p,.inl q)
  | (p,.inr w) => Fin.addCases (fun i => .inl (p,.inr i)) (fun i => .inr (p,.inr i)) w

def append (C : Batch F u v) (D : Batch G u v) (c : Int) : Batch (F.append G c) u v where
  first := fork ((grid u v).pair (blocks d x y))
    (Dense.distinct_pair _ _ grid_nd blocks_nd) C.first D.first
    ((grid u v).pair (Combine.keys d x y (e+f)))
    (Dense.distinct_pair _ _ grid_nd keys_nd) chooseFirst
  right := fork (blocks d y z) blocks_nd C.right D.right (Schedule.fin (r+s)) (List.nodup_finRange _) branch
  decode := decoders (blocks d x z) blocks_nd C.decode D.decode c
  first_ok X p o := by
    erw [fork_eval]
    cases o with
    | inl q => exact C.first_ok X p (.inl q)
    | inr w =>
      induction w using Fin.addCases with
      | left i =>
        simp only [chooseFirst,Fin.addCases_left,Sum.elim_inl,C.first_ok]
        have h := F.left G c (.inr i)
        simp only [ListForm.reindex] at h
        exact congr_sum _ (fun j _ => congrArg (· * X (p,j)) (congrFun h j).symm)
      | right j =>
        simp only [chooseFirst,Fin.addCases_right,Sum.elim_inr,D.first_ok]
        have h := F.right_row G c (.inr j)
        simp only [ListForm.reindex] at h
        exact congr_sum _ (fun i _ => congrArg (· * X (p,i)) (congrFun h i).symm)
  right_ok X w := by
    erw [fork_eval]
    induction w using Fin.addCases <;>
      simp only [branch,Fin.addCases_left,Fin.addCases_right,Sum.elim_inl,Sum.elim_inr,
        C.right_ok,D.right_ok,ListForm.append]
  decode_ok X o := by
    rw [decoders_eval]
    apply congr_sum
    intro w _
    induction w using Fin.addCases <;>
      simp only [ListForm.append,Fin.addCases_left,Fin.addCases_right,entry C,entry D]

theorem append_spec {l t o : Nat} (C : Batch F u v) (D : Batch G u v) (c : Int)
    (hc : Heights C l t o) (hd : Heights D l t o) (h : c.natAbs ≤ 2^o) :
    let E := append C D c
    Heights E l t o ∧ E.first.cost ≤ C.first.cost + D.first.cost + u*v*(d*(x*y)) ∧
      E.right.cost ≤ C.right.cost + D.right.cost + d*(y*z) ∧
      E.decode.cost ≤ C.decode.cost + D.decode.cost + 4*(d*(x*z)) := by
  obtain ⟨lc,lh⟩ := fork_bound ((grid u v).pair (blocks d x y))
    (Dense.distinct_pair _ _ grid_nd blocks_nd) C.first D.first
    ((grid u v).pair (Combine.keys d x y (e+f)))
    (Dense.distinct_pair _ _ grid_nd keys_nd) chooseFirst hc.1 hd.1
  obtain ⟨rc,rh⟩ := fork_bound (blocks d y z) blocks_nd C.right D.right
    (Schedule.fin (r+s)) (List.nodup_finRange _) branch hc.2.1 hd.2.1
  obtain ⟨oc,oh⟩ := decoders_bound (blocks d x z) blocks_nd C.decode D.decode c hc.2.2 hd.2.2 h
  simp only [Schedule.size_pair,grid_size,show (blocks d x y).size = d*(x*y) by simp [blocks],
    show (blocks d y z).size = d*(y*z) by simp [blocks],
    show (blocks d x z).size = d*(x*z) by simp [blocks]] at lc rc oc
  exact ⟨⟨lh,rh,oh⟩,lc,rc,oc⟩

def empty : Batch (IntegralList.merge ([] : List (Piece (Target d x y z)))) u v where
  first := Bank.ports (start ((grid u v).pair (blocks d x y))
    (Dense.distinct_pair _ _ grid_nd blocks_nd))
    ((grid u v).pair (Combine.keys d x y 0)) (Dense.distinct_pair _ _ grid_nd keys_nd)
    (fun p => .inl (p.1,p.2.elim id Fin.elim0))
  right := Bank.ports (start (blocks d y z) blocks_nd) (Schedule.fin 0)
    (List.nodup_finRange _) Fin.elim0
  decode := Bank.ports (start (Schedule.fin 0) (List.nodup_finRange _)) (blocks d x z)
    blocks_nd (fun _ => .inr ())
  first_ok X p q := by
    cases q with
    | inr w => exact Fin.elim0 w
    | inl j =>
      have h := initial ((grid u v).pair (blocks d x y))
        (Dense.distinct_pair _ _ grid_nd blocks_nd) X
      refine (congrFun h (p,j)).trans ?_
      symm
      refine Eq.trans ?_ (pick _ blocks_nd j ((blocks d x y).covers j) (fun i => X (p,i)))
      apply congr_sum
      intro i _
      change (if i = j then 1 else 0) * X (p,i) = _
      simp [delta,eq_comm]
  right_ok _ i := Fin.elim0 i
  decode_ok X _ := start_zero (Schedule.fin 0) (List.nodup_finRange _) X

theorem empty_spec (l t o : Nat) :
    let C := empty (d:=d) (x:=x) (y:=y) (z:=z) (u:=u) (v:=v)
    Heights C l t o ∧ C.first.cost = u*v*(d*(x*y)) ∧
      C.right.cost = d*(y*z) ∧ C.decode.cost = 0 := by
  refine ⟨⟨fun _ _ h => False.elim (List.not_mem_nil h),
    fun _ _ h => False.elim (List.not_mem_nil h),fun _ _ h => False.elim (List.not_mem_nil h)⟩,?_⟩
  change ((grid u v).pair (blocks d x y)).size = _ ∧
    (blocks d y z).size = _ ∧ (Schedule.fin 0).size = _
  simp [blocks]

end ThinMatmul.BatchBuilder
