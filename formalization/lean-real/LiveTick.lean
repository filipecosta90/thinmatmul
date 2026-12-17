import Adaptive
import LiveInPlace
import LiveBridge

/-! As a path consumes the stamped jobs, record exactly the prefix
of the full clock which has been consumed. -/
namespace ThinMatmul.LiveChart
open PackedBranch (Job Shapes Dots Plan)
open PackedBranch.Parallel (Method Flow)
open PackedBranch.Parallel.Physical (Step)
open PackedBranch.Parallel.Test (entry)
open IntegralAlgebra (K)
open ThinMatmul.Dyadic (Pair)
open Adaptive (cfg)
open LiveCap (Site Stamp)
open LiveCap.Inventory
open Cut (Piece)
open PackedHistory (Policy History Batch Rank execute)
open ReaderPolicy (ideal Frame)
open ReaderPolicy.Shared (ranks)
open Front (address)
open scoped Classical
noncomputable section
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
    {v : History bs} {lay : Layout u I F₀}
namespace Ticket
variable (T : Ticket z p)

def AtTick (t : ℕ) {bs : List Batch} (P : Policy ℕ bs) (v : History bs) : Prop :=
  (∀ i, T.got[t+i]? = (execute P v)[i]?) ∧
  ∃ prev, ∀ i, ideal T.reader T.ranks [] (t+i) = ideal P v prev i

theorem begin_tick : T.AtTick 0 T.reader T.ranks := by
  refine ⟨fun i => ?_,[],fun i => ?_⟩ <;> rw [Nat.zero_add]
  rfl

variable {l : PackedBranch.Layout s j} {h : Rank j.batch}
  {R : List ℕ → Policy ℕ bs}

theorem tick (ok : T.AtTick t (bs:=j.batch::bs) (PackedLink.active l.active,R) (h,v)) :
    (∃ r : Frame ℕ, ideal T.reader T.ranks [] t = some r ∧ r.batch = j.batch ∧
      r.roots = l.active.roots.map Fin.val ∧ T.got[t]?.getD [] = (l.active.exchange h).map Fin.val) ∧
    T.AtTick (t+1) (R ((PackedLink.active l.active).exchange h)) v := by
  obtain ⟨e,a,g⟩ := ok
  have hit := g 0
  have rank := e 0
  rw [Nat.add_zero] at rank hit
  refine ⟨⟨⟨a,j.batch,l.active.roots.map Fin.val⟩,hit,rfl,rfl,?_⟩,
    fun i => ?_,a++[(PackedLink.active l.active).exchange h],fun i => ?_⟩
  · rw [rank]
    exact PackedLink.exchange ..
  · rw [Nat.add_right_comm,Nat.add_assoc,e];rfl
  · rw [Nat.add_right_comm,Nat.add_assoc,g];rfl

theorem room (b : Inside z x (e::es) y₀) :
    b.pre.length < (stamps n p.1).length := by
  have eq := congrArg List.length b.eq
  rw [List.length_append,List.length_cons] at eq
  omega

end Ticket
end
end ThinMatmul.LiveChart
