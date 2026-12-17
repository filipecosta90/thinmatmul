import Adaptive
import LiveTick
import LiveInPlaceStep

/-! A single time layer is compared on all scheduled rows. These
are the addresses used by the simulation of an entire ticket. -/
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

def One (hm : 0 < m) (x : Board s n k (stamps n p.1 ++ ts) A₀) : Prop :=
  ∀ {e : Stamp} {es : List Stamp} {V : Dots}
    {y : Board s n k ((e::es) ++ ts) V} {j : Job} {method : Method (K hm) j}
    {I : ℕ} {f : Layout u I F₀} {stepInfo : Frame ℕ}
    (b : Inside z x (e::es) y) (a : PackedBranch.Layout s j)
    (h : Rank j.batch) (r : Match (cfg n z) e method) (_ : ExactMethod method)
    (_ : T.InPlace b b.pre.length a.start)
    (_ : T.InPlace (b.advance a h r) (b.pre.length+1) (a.next h))
    (old : First I V a.start ↪ Waiting I x × p.2.Local)
    (new : First I ((play y a r).leave a h) (a.next h) ↪ Waiting I x × p.2.Local)
    (_ : T.Spots b m b.pre.length old)
    (_ : T.Spots (b.advance a h r) m (b.pre.length+1) new)
    (pass : p.2.Pass f) (hI : 0 < I)
    (key : Waiting I x ↪ p.2.Other I)
    (physical : Waiting I x × p.2.Local ↪ First I u.kept F₀)
    (_ : ∀ i l, pass.axis.chart.run (key i,l) = physical (i,l))
    (_ : ∀ i, pass.issued (key i) = T.code)
    (sched : Schedule (First I u.kept F₀))
    (_ : ideal T.reader T.ranks [] b.pre.length = some stepInfo)
    (_ : stepInfo.batch = j.batch)
    (_ : stepInfo.roots = a.active.roots.map Fin.val)
    (_ : T.got[b.pre.length]?.getD [] = (a.active.exchange h).map Fin.val),
    Step (Flow.rows I V a.start) (Flow.rows I ((play y a r).leave a h) (a.next h))
      (Front.address (old.trans physical)) (Front.address (new.trans physical))
      (entry (play y a r) I a h)
      (operator hm (pass.run m hI) T.got sched b.pre.length)

def SpotsExist (m : ℕ) (x : Board s n k (stamps n p.1 ++ ts) A₀) : Prop :=
  ∀ {V : Dots} {F : Shapes s} {es : List Stamp} {y : Board s n k (es ++ ts) V}
    (b : Inside z x es y) (t I : ℕ) (_ : T.InPlace b t F),
    ∃ e : First I V F ↪ Waiting I x × p.2.Local, T.Spots b m t e ∧
      ∀ e' : First I V F ↪ Waiting I x × p.2.Local, T.Spots b m t e' → e' = e

def Run (b : Inside z x es y) (f : Flow (K hm) s W q V)
    {bs : List Batch} (v : History bs)
    (d : Inside z x [] sink) (g : Flow (K hm) s W q' U) (t : ℕ) : Prop :=
  ∀ {I : ℕ} {lay : Layout u I F₀}
    (pass : p.2.Pass lay) (hI : 0 < I)
    (key : Waiting I x ↪ p.2.Other I)
    (physical : Waiting I x × p.2.Local ↪ First I u.kept F₀)
    (_ : ∀ i l, pass.axis.chart.run (key i,l) = physical (i,l))
    (_ : ∀ i, pass.issued (key i) = T.code)
    (sched : Schedule (First I u.kept F₀))
    (start : First I V F ↪ Waiting I x × p.2.Local)
    (finish : First I U F' ↪ Waiting I x × p.2.Local)
    (_ : T.Spots b m t start) (_ : T.Spots d m (stamps n p.1).length finish)
    (endRow : First I W G) (w : History (jobs'.map Job.batch))
    (r : First I u.kept F₀ → K hm),
    g.Simulates I w endRow.val (address (finish.trans physical)) r →
    ∃ h, ReaderPolicy.Shared.ranks h = ReaderPolicy.Shared.ranks v ++ ReaderPolicy.Shared.ranks w ∧
    f.Simulates I h endRow.val (address (start.trans physical))
      (Window.compose ((List.range' t es.length).map
        (operator hm (pass.run m hI) T.got sched)) r)

end Ticket
end
end ThinMatmul.LiveChart
