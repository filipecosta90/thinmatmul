import Adaptive
import LiveOne

/-! Stitch consecutive single-layer steps by using the same
intermediate embedding for the end of one and the start of the next.
The terminal embedding is selected before the outside layout. -/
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

variable {bs' : List Batch}

set_option maxHeartbeats 1400000 in
theorem walk (one : T.One hm x) (haveSpots : T.SpotsExist m x)
    (path : Path z y f es P v sink g) (b : Inside z x es y)
    (ok : T.InPlace b t F) (tick : T.AtTick t P v) :
    ∃ d : Inside z x [] sink, T.InPlace d (stamps n p.1).length F' ∧ T.Run b f v d g t := by
  induction es generalizing V F jobs bs t with
  | nil =>
    cases path with
    | nil =>
      have e : (stamps n p.1).length = t := by
        have eq := congrArg List.length b.eq
        rw [List.append_nil,ok.1] at eq
        exact eq
      refine ⟨b,e.symm ▸ ok,?_⟩
      intro I lay pass hI key physical chart issued sched first last left right endRow w r sim
      rw [e] at right
      obtain ⟨_,_,uniq⟩ := haveSpots b t I ok
      have eq := (uniq first left).trans (uniq last right).symm
      subst last
      exact ⟨w,rfl,sim⟩
  | cons e es ih =>
    cases path with
    | cons y l tail r exact' children h R v path =>
      obtain ⟨⟨info,hit,batch,roots,rank⟩,tick'⟩ := T.tick tick
      have next := T.in_place_step b l h r ok hit batch roots rank
      obtain ⟨d,final,run⟩ := ih path (b.advance l h r) next tick'
      refine ⟨d,final,?_⟩
      intro I lay pass hI key physical chart issued sched first last left right endRow w a sim
      obtain ⟨mid,hmid,_⟩ := haveSpots _ _ I next
      obtain ⟨rest,ranks,sub⟩ := run pass hI key physical chart issued sched mid last
        hmid right endRow w a sim
      have atTime := ok.1
      subst t
      have step := one b l h r exact' ok next first mid left hmid pass hI key physical
        chart issued sched hit batch roots rank
      refine ⟨(h,rest),congrArg (List.cons h.val) ranks,?_⟩
      erw [Flow.Simulates]
      exact ⟨_,_,_,step,sub,rfl⟩

end Ticket
end
end ThinMatmul.LiveChart
