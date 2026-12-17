import Adaptive
import ChainRouteMeasure

/-! Identify the residual flow with the actual child reached by the
specified prefix of exchanges, retaining the exact method certificates. -/
namespace ThinMatmul.LiveCap.Inventory
open PackedBranch (Job Dots Shapes Plan Layout)
open PackedBranch.Parallel (Flow Method)
open IntegralAlgebra (K)
open PackedHistory (Rank Batch Policy History)
open Adaptive (cfg)
open ReaderPolicy.Shared
noncomputable section
variable {m n s k : ℕ} {hm : 0 < m} {j : Job} {V W : Dots}
    {z : Adaptive} {e : Stamp} {es rs ts : List Stamp}
    {bs cs : List Batch} {P : Policy ℕ bs} {v : History bs}
    {R : Policy ℕ cs} {ws : List (List Stamp)} {x : Board s n k es V}
    {jobs : List Job} {F G : Shapes s} {q : Plan s jobs F G}
    {f : Flow (K hm) s W q V} {y : Board s n k ts W}


inductive Path (z : Adaptive) {s n k : ℕ} {m : ℕ} {hm : 0 < m}
    {W : Dots} {G : Shapes s} :
    {V : Dots} → {es : List Stamp} → Board s n k es V →
    {jobs : List Job} → {F : Shapes s} → {q : Plan s jobs F G} → Flow (K hm) s W q V →
    List Stamp → {bs : List Batch} → Policy ℕ bs → History bs →
    {U : Dots} → {ts : List Stamp} → Board s n k ts U →
    {jobs' : List Job} → {F' : Shapes s} → {q' : Plan s jobs' F' G} → Flow (K hm) s W q' U → Prop
  | nil {V : Dots} {es : List Stamp} (x : Board s n k es V)
      {jobs : List Job} {F : Shapes s} {q : Plan s jobs F G} (f : Flow (K hm) s W q V) :
      Path z x f [] (bs:=[]) () () x f
  | cons {V U : Dots} {e : Stamp} {es rs ts : List Stamp} {j : Job}
      {jobs jobs' : List Job} {F' : Shapes s} {q' : Plan s jobs' F' G} {u : Method (K hm) j}
      {bs : List Batch} (x : Board s n k (e::es) V) (l : Layout s j)
      (tail : ∀ h, Plan s jobs (l.next h) G) (r : Match (cfg n z) e u)
      (exact : ExactMethod u) (g : ∀ h, Flow (K hm) s W (tail h) ((play x l r).leave l h))
      (h : Rank j.batch) (P : List ℕ → Policy ℕ bs) (v : History bs)
      {y : Board s n k ts U} {f' : Flow (K hm) s W q' U}
      (rest : Path z (advance x l h r) (g h) rs (P ((PackedLink.active l.active).exchange h)) v y f') :
      Path z x (q:=.fork l tail) (.fork (play x l r) g) (e::rs) (bs:=j.batch::bs)
        (PackedLink.active l.active,P) (h,v) y f'

theorem Path.sweep {U : Dots} {y : Board s n k ts U}
    {jobs' : List Job} {F' : Shapes s} {q' : Plan s jobs' F' G} {f' : Flow (K hm) s W q' U}
    (h : Path z x f rs P v y f') : Sweep z x rs P v y := by
  induction h with
  | nil => exact .nil _
  | cons x l tail r exact g h P v _ ih => exact .cons x l h r P v ih

theorem Mapped.path (h : Mapped (cfg n z) rs ws x f)
    (slice : Segment P v (PackedLink.natural q.policy) R) (length : rs.length = bs.length) :
    ∃ (V' : Dots) (es' : List Stamp) (y : Board s n k es' V')
      (jobs' : List Job) (F' : Shapes s) (q' : Plan s jobs' F' G)
      (f' : Flow (K hm) s W q' V'),
      Path z x f rs P v y f' ∧ Mapped (cfg n z) [] ws y f' ∧
        policyPair (PackedLink.natural q'.policy) = policyPair R := by
  induction rs generalizing bs es jobs F V with
  | nil =>
    cases bs with
    | nil => exact ⟨V,es,x,jobs,F,q,f,.nil x f,h,slice.empty⟩
    | cons => contradiction
  | cons e rs ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      cases h with
      | @fork _ _ _ _ _ _ j jobs _ _ x l tail r exact g children =>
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
        exact ⟨V',es',y,jobs',F',q',f',.cons x l tail r exact g h P v sweep,mapped,same⟩

theorem Mapped.path_at {x : Board s n k (rs ++ ts) V} (h : Mapped (cfg n z) rs ws x f)
    (slice : Segment P v (PackedLink.natural q.policy) R) (length : rs.length = bs.length) :
    ∃ (V' : Dots) (y : Board s n k ts V')
      (jobs' : List Job) (F' : Shapes s) (q' : Plan s jobs' F' G)
      (f' : Flow (K hm) s W q' V'),
      Path z x f rs P v y f' ∧ Mapped (cfg n z) [] ws y f' ∧
        policyPair (PackedLink.natural q'.policy) = policyPair R := by
  obtain ⟨V',es',y,jobs',F',q',f',sweep,mapped,same⟩ := h.path slice length
  have e : ts = es' := List.append_cancel_left sweep.sweep.shape
  subst es'
  exact ⟨V',y,jobs',F',q',f',sweep,mapped,same⟩

end
end ThinMatmul.LiveCap.Inventory
