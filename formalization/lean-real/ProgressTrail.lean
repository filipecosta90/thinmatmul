import LiveFinish

/-! Deterministic replay of a single board, retaining the addresses at the cut.
The method carried by each frame determines the inventory update. -/
set_option maxHeartbeats 1300000
set_option maxRecDepth 4600
set_option cleanup.letToHave false
namespace ThinMatmul.LiveChart
open PackedBranch (Job Shapes Dots Plan)
open PackedBranch.Parallel (Method Flow)
open IntegralAlgebra (K)
open Adaptive (cfg)
open LiveCap (Site Stamp)
open LiveCap.Inventory
open Cut (Piece)
open PackedHistory (Policy History Batch Rank)
open ReaderPolicy.Shared (ranks)
variable {m n d s k I t : ℕ} {hm : 0 < m} {z : Adaptive}
    {jobs₀ jobs jobs' : List Job} {F₀ F G F' : Shapes s} {A V W U : Dots}
    {u : Site n d s jobs₀ A} {p : Piece u F₀}
    {q : Plan s jobs F G} {q' : Plan s jobs' F' G}
    {f : Flow (K hm) s W q V} {g : Flow (K hm) s W q' U}
    {A₀ : Dots} {e : Stamp} {es ts : List Stamp}
    {x : Board s n k (stamps n p.1 ++ ts) A₀} {y : Board s n k (es ++ ts) V}
    {y₀ : Board s n k ((e::es) ++ ts) V}
    {sink : Board s n k ts U}
    {j : Job} {method : Method (K hm) j} {bs : List Batch} {P : Policy ℕ bs}
    {v : History bs} {ws : List (List Stamp)}
    {cs : List Batch} {R : Policy ℕ cs}
namespace Ticket

structure Trail (T : Ticket z p) (b : Inside z x es y)
    (f : Flow (K hm) s W q V) {bs : List Batch} (P : Policy ℕ bs) (v : History bs)
    (ws : List (List Stamp)) {cs : List Batch} (R : Policy ℕ cs) (t : ℕ) where
  target : Dots
  board : Board s n k ts target
  rest : List Job
  src : Shapes s
  plan : Plan s rest src G
  flow : Flow (K hm) s W plan target
  path : Path z y f es P v board flow
  mapped : Mapped (cfg n z) [] ws board flow
  clock : policyPair (PackedLink.natural plan.policy) = policyPair R
  last : Inside z x [] board
  final : T.InPlace last (stamps n p.1).length src
  runs : T.Run b f v last flow t

open PackedBranch.Parallel (Frame)

structure Decompose (y : Board s n k ((e::es) ++ ts) V)
    (l : PackedBranch.Layout s j) (tail : ∀ h, Plan s jobs (l.next h) G)
    (frame : Frame (K hm) j V)
    (g : ∀ h, Flow (K hm) s W (tail h) (frame.leave l h))
    (z : Adaptive) (ws : List (List Stamp)) (u : Method (K hm) j) : Prop where
  yes : Match (cfg n z) e u
  eq : frame = play y l yes
  exact_method : ExactMethod u
  children : ∀ h, Mapped (cfg n z) es ws (advance y l h yes)
    ((eq ▸ g : ∀ a, Flow (K hm) s W (tail a) ((play y l yes).leave l a)) h)

def parsed (z : Adaptive) (ws : List (List Stamp)) (y : Board s n k ((e::es) ++ ts) V) :
    {jobs : List Job} → {F : Shapes s} → {q : Plan s jobs F G} → Flow (K hm) s W q V → Prop
  | _,_,_,@Flow.fork _ _ _ _ _ _ _ _ l tail frame g => Decompose y l tail frame g z ws frame.method
  | _,_,_,_ => False

theorem decomposed (h : Mapped (cfg n z) (e::es) ws y₀ f) :
    parsed z ws y₀ f := by
  cases h with
  | fork _ _ _ r yes children => exact ⟨r,rfl,yes,children⟩

theorem peelPrefix {l : PackedBranch.Layout s j} {tail : ∀ h, Plan s jobs (l.next h) G}
    {a : PackedHistory.Active ℕ j.batch} {P : List ℕ → Policy ℕ bs} {h : Rank j.batch}
    (slice : Segment (bs:=j.batch::bs) (a,P) (h,v)
      (PackedLink.natural (Plan.fork l tail).policy) R) :
    a = PackedLink.active l.active ∧ Segment (P ((PackedLink.active l.active).exchange h)) v
      (PackedLink.natural (tail h).policy) R := by
  obtain ⟨head,sub⟩ := slice.step
  change a = PackedLink.active l.active at head
  subst a
  change Segment _ _ ((PackedLink.natural (Plan.fork l tail).policy).2
    ((PackedLink.active l.active).exchange h)) _ at sub
  rw [policy_next l tail h] at sub
  exact ⟨rfl,sub⟩

def trail (T : Ticket z p) (es : List Stamp) {V} {y : Board s n k (es ++ ts) V}
    {jobs : List Job} {F : Shapes s} {q : Plan s jobs F G} {bs : List Batch} {t : ℕ}
    (b : Inside z x es y) (f : Flow (K hm) s W q V)
    (P : Policy ℕ bs) (v : History bs) (R : Policy ℕ cs)
    (mapped : Mapped (cfg n z) es ws y f)
    (slice : Segment P v (PackedLink.natural q.policy) R) (length : es.length = bs.length)
    (ok : T.InPlace b t F) (tick : T.AtTick t P v) :
    Trail T b f P v ws R t := by
  have one : T.One hm x := T.apply_single hm x
  have haveSpots : T.SpotsExist m x := fun {_ _ _ _} => T.arranged m x
  cases es with
  | nil =>
    cases bs with
    | cons => contradiction
    | nil =>
      have e : (stamps n p.1).length = t := by
        have eq := congrArg List.length b.eq
        rw [List.append_nil,ok.1] at eq
        exact eq
      refine ⟨V,y,jobs,F,q,f,.nil y f,mapped,slice.empty,b,e.symm ▸ ok,?_⟩
      intro I lay pass hI key physical chart issued sched first last left right endRow w r sim
      rw [e] at right
      obtain ⟨_,_,uniq⟩ := haveSpots b t I ok
      have eq := (uniq first left).trans (uniq last right).symm
      subst last
      exact ⟨w,rfl,sim⟩
  | cons e es =>
    cases bs with
    | nil => contradiction
    | cons a bs =>
      have fact := decomposed mapped
      cases f with
      | done => exact False.elim fact
      | sort => exact False.elim fact
      | @fork j _ jobs _ l tail frame g =>
        change Decompose y l tail frame g z ws frame.method at fact
        generalize hmeth : frame.method = u₁ at fact
        obtain ⟨r,ef,exact',children⟩ := fact
        subst frame
        have eq := (List.cons.inj slice.shape).1
        change j.batch = a at eq
        subst a
        obtain ⟨A,P⟩ := P
        obtain ⟨h,v⟩ := v
        obtain ⟨head,sub⟩ := peelPrefix slice
        subst A
        have step := T.tick tick
        have next : T.InPlace (b.advance l h r) (t+1) (l.next h) := by
          obtain ⟨info,hit,batch,roots,rank⟩ := step.1
          exact T.in_place_step b l h r ok hit batch roots rank
        refine (fun w : Trail T (b.advance l h r) (g h) _ v ws R (t+1) => ?_) (trail T es (b.advance l h r) (g h) _ v R (children h) sub
          (Nat.succ.inj length) next step.2)
        refine ⟨w.target,w.board,w.rest,w.src,w.plan,w.flow,
          .cons y l tail r exact' g h P v w.path,w.mapped,w.clock,w.last,w.final,?_⟩
        obtain ⟨⟨info,hit,batch,roots,rank⟩,tick'⟩ := step
        intro I lay pass hI key physical chart issued sched first last left right endRow rank' a sim
        obtain ⟨mid,hmid,_⟩ := haveSpots _ _ I next
        obtain ⟨rest,ranks,sub'⟩ := w.runs pass hI key physical chart issued sched mid last
          hmid right endRow rank' a sim
        have atTime := ok.1
        subst t
        have st := one b l h r exact' ok next first mid left hmid pass hI key physical
          chart issued sched hit batch roots rank
        refine ⟨(h,rest),congrArg (List.cons h.val) ranks,?_⟩
        erw [Flow.Simulates]
        exact ⟨_,_,_,st,sub',rfl⟩
termination_by structural es

end Ticket
end ThinMatmul.LiveChart
