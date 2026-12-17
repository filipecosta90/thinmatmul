import Adaptive
import ChainRouteSegment
import ChainRouteSweep

/-! Take a window from the head of a mapped flow. The residual policy
is kept as a dependent pair so the next cut uses its exact types. -/
namespace ThinMatmul.LiveCap.Inventory
open PackedBranch (Job Dots Shapes Plan)
open PackedBranch.Parallel (Flow)
open IntegralAlgebra (K)
open PackedHistory (Rank Batch Policy History)
open Adaptive (cfg)
noncomputable section
variable {m n s k : ℕ} {hm : 0 < m} {j : Job} {V W : Dots}
    {z : Adaptive} {e : Stamp} {es rs ts : List Stamp}
    {bs cs qs : List Batch} {P : Policy ℕ bs} {v : History bs}
    {R : Policy ℕ cs} {Q : Policy ℕ qs}
    {ws : List (List Stamp)} {x : Board s n k es V}
    {jobs : List Job} {F G : Shapes s} {q : Plan s jobs F G}
    {f : Flow (K hm) s W q V}

theorem Segment.shape (h : Segment P v Q R) : qs = bs ++ cs := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => exact congrArg (List.cons _) ih

abbrev policyPair {qs : List Batch} (Q : Policy ℕ qs) : Σ bs, Policy ℕ bs := ⟨qs,Q⟩

theorem Segment.empty {P : Policy ℕ []} {v : History []} (h : Segment P v Q R) :
    policyPair Q = policyPair R := by cases h; rfl

theorem Segment.step {b : Batch} {P : Policy ℕ (b::bs)} {v : History (b::bs)}
    {Q : Policy ℕ (b::qs)} (h : Segment P v Q R) :
    P.1 = Q.1 ∧ Segment (P.2 (Q.1.exchange v.1)) v.2 (Q.2 (Q.1.exchange v.1)) R := by
  cases h
  exact ⟨rfl,by assumption⟩

theorem policy_next (l : PackedBranch.Layout s j) (tail : ∀ h, Plan s jobs (l.next h) G)
    (h : Rank j.batch) :
    (PackedLink.natural (Plan.fork l tail).policy).2
      ((PackedLink.active l.active).exchange h) = PackedLink.natural (tail h).policy := by
  have e := PackedLink.step l.active (Plan.fork l tail).policy.2 h
  rw [Plan.policy_fork] at e
  exact e

theorem Mapped.consume (h : Mapped (cfg n z) rs ws x f)
    (slice : Segment P v (PackedLink.natural q.policy) R) (length : rs.length = bs.length) :
    ∃ (V' : Dots) (es' : List Stamp) (y : Board s n k es' V')
      (jobs' : List Job) (F' : Shapes s) (q' : Plan s jobs' F' G)
      (f' : Flow (K hm) s W q' V'),
      Sweep z x rs P v y ∧ Mapped (cfg n z) [] ws y f' ∧
        policyPair (PackedLink.natural q'.policy) = policyPair R := by
  induction rs generalizing bs es jobs F V with
  | nil =>
    cases bs with
    | nil => exact ⟨V,es,x,jobs,F,q,f,.nil x,h,slice.empty⟩
    | cons => contradiction
  | cons e rs ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      cases h with
      | @fork _ _ _ _ _ _ j jobs _ _ x l tail r exact _ children =>
        have eq := (List.cons.inj slice.shape).1
        change j.batch = b at eq
        subst b
        obtain ⟨A,P⟩ := P
        obtain ⟨h,v⟩ := v
        obtain ⟨head,next⟩ := slice.step
        change A = PackedLink.active l.active at head
        subst A
        change Segment _ _ ((PackedLink.natural (Plan.fork l tail).policy).2
          ((PackedLink.active l.active).exchange h)) _ at next
        rw [policy_next l tail h] at next
        obtain ⟨V',es',y,jobs',F',q',f',sweep,mapped,same⟩ :=
          ih (children h) next (Nat.succ.inj length)
        exact ⟨V',es',y,jobs',F',q',f',.cons x l h r P v sweep,mapped,same⟩

end
end ThinMatmul.LiveCap.Inventory
