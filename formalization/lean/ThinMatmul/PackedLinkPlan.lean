import ThinMatmul.PackedLinkPlacement
import ThinMatmul.PackedBranchCounts
import ThinMatmul.PackedBranchGroup

/-!
The class mask can be computed from the actual split layout at
every node of a branch plan. Both adaptive and sorted nodes use
the selected binary word in the order of the active positions.
-/
namespace ThinMatmul.PackedLink
open PackedHistory ReaderPolicy
open PackedBranch (Job Plan Shapes Group Dots batches cut extend)
variable {s : Nat} {j : Job} {jobs : List Job} {F G : Shapes s}

def inLayout (a : Fin 3) (x : Bits Nat) (f : PackedBranch.Layout s j)
    (r : Rank j.batch) (t : Nat) : Bool :=
  decide (a = j.batch.held) || (List.finRange j.batch.s).all (fun i =>
    decide (label (x t (f.position i).val) = f.active.labels r i))

theorem layout_iff (a : Fin 3) (x : Bits Nat) (f : PackedBranch.Layout s j)
    (r : Rank j.batch) (t : Nat) :
    inLayout a x f r t = true ↔
      (a ≠ j.batch.held → ∀ i ∈ (active f.active).roots,
        x t i = true ↔ i ∈ (active f.active).exchange r) := by
  simp only [inLayout,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_finRange,true_implies]
  have e : ∀ i, f.active.labels r i =
      if (f.position i).val ∈ (active f.active).exchange r then (3:Fin 4) else 0 := by
    intro i
    simp only [Active.labels,f.root_eq,exchange,val_mem]
  simp only [e,label_eq]
  constructor
  · rintro (h|h) ne i hi
    · contradiction
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hz
      exact h k
  · intro h
    by_cases hit : a = j.batch.held
    · exact .inl hit
    · exact .inr fun i => h hit _ (List.mem_map.mpr
        ⟨f.position i,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩,rfl⟩)

noncomputable def planTest (a : Fin 3) (x : Bits Nat) :
    {jobs : List Job} → {F G : Shapes s} → Plan s jobs F G →
    History (jobs.map Job.batch) → Nat → Bool
  | _,_,_,.done _ _ _,_,_ => true
  | _,_,_,.fork f g,(r,w),t => inLayout a x f r t && planTest a x (g r) w (t+1)
  | _,_,_,.sort f g,(r,w),t => inLayout a x f r t && planTest a x g w (t+1)

theorem branch_step {bs : List Batch} {b : Batch} (a : Fin 3) (x : Bits Nat)
    (P : Policy (Fin s) (b::bs)) (r : Rank b) (w : History bs) (t : Nat) :
    Branches a x (natural P) (r,w) t ↔
      (a ≠ b.held → ∀ i ∈ (active P.1).roots, x t i = true ↔ i ∈ (active P.1).exchange r) ∧
      Branches a x (natural (P.2 (P.1.exchange r))) w (t+1) := by
  obtain ⟨A,P⟩ := P
  simp only [natural,Branches,exchange,back_map]

theorem plan_iff (a : Fin 3) (x : Bits Nat) (P : Plan s jobs F G)
    (w : History (jobs.map Job.batch)) (t : Nat) :
    planTest a x P w t = true ↔ Branches a x (natural P.policy) w t := by
  induction P generalizing t with
  | done => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | @fork j l G f g ih =>
    obtain ⟨r,w⟩ := w
    rw [planTest,Bool.and_eq_true,layout_iff,ih]
    have h := branch_step a x (b:=j.batch) (bs:=l.map Job.batch) (Plan.fork f g).policy r w t
    rw [show (Plan.fork f g).policy.1 = f.active by rfl,Plan.policy_fork] at h
    exact h.symm
  | @sort j l G f g ih =>
    obtain ⟨r,w⟩ := w
    rw [planTest,Bool.and_eq_true,layout_iff,ih]
    exact (branch_step a x (b:=j.batch) (bs:=l.map Job.batch) (Plan.sort f g).policy r w t).symm

theorem extend_iff {bs cs : List Batch} (a : Fin 3) (x : Bits Nat)
    (P : Policy (Fin s) bs) (Q : Policy (Fin s) cs) (w : History (bs++cs)) (t : Nat) :
    Branches a x (natural (extend Q P)) w t ↔
      Branches a x (natural P) (cut cs bs w).1 t ∧
      Branches a x (natural Q) (cut cs bs w).2 (t+bs.length) := by
  induction bs generalizing t with
  | nil => exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩
  | cons b bs ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨r,w⟩ := w
    simp only [extend,natural,Branches,cut,exchange,back_map,List.length_cons]
    rw [ih, and_assoc,show t+1+bs.length = t+(bs.length+1) by omega]

variable {H : Nat} {V : Dots} {blocks : List (List Job)}

noncomputable def groupTest (a : Fin 3) (x : Bits Nat) :
    {blocks : List (List Job)} → {V : Dots} → {F G : Shapes s} →
    Group s H blocks V F G → History (batches blocks) → Nat → Bool
  | _,_,_,_,.done,_,_ => true
  | _,_,_,_,@Group.step _ _ jobs bs _ _ _ _ P _ _ g,w,t =>
    let y := cut (batches bs) (jobs.map Job.batch) w
    planTest a x P y.1 t && groupTest a x g y.2 (t+(jobs.map Job.batch).length)

theorem group_iff (a : Fin 3) (x : Bits Nat) (g : Group s H blocks V F G)
    (w : History (batches blocks)) (t : Nat) :
    groupTest a x g w t = true ↔ Branches a x (natural g.policy) w t := by
  induction g generalizing t with
  | done => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | step P _ _ g ih =>
    simp only [groupTest,Group.policy,Bool.and_eq_true,plan_iff,ih]
    exact (extend_iff a x P.policy g.policy w t).symm

end ThinMatmul.PackedLink
