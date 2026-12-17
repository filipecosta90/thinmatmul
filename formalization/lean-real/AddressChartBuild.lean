import AddressChartActive
import SeedChart

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open BlockVariance
open SpareCopies ReaderPolicy WindowPower
open ChainRows.Prefix.Machine
open ChainRows.Prefix.Machine.Space
open PackedBranch (Job Dots Shapes Plan)
open LiveCap (Site Marked)
open LiveChart (First)
open Adaptive (cfg)
open Cascade.Compile (Poly)
open LiveChart.Cost (Room layoutFee)
variable {n d s N I m r h c B τ Q : ℕ} {V : Dots} {jobs : List Job} {F G : Shapes s}
    {q : Plan s jobs F G} {u : Site n d s jobs V} {z : Adaptive}
    {X Y U S A T : Type}

set_option cleanup.letToHave false
open ChainRows.Prefix (Cells)
open PackedBranch.Parallel (Flow)
open PackedBranch (returned)
open PackedHistory (History)
open SingleRun.Spare (reserved)
open ColumnX (padded)
open VectorBranch (Selected)
open LiveChart (Cut Addresses End Recognized onRow physical)
variable [DecidableEq S] [DecidableEq A] {α : ℕ}

/-- A chart constructed from a flow has the charged grades on all
physical rows, for every valid choice of script and passive schedule. -/
theorem chart_grades (all : Schedule S) (nd : all.entries.Nodup) (size : all.size ≤ B)
   (o : LiveChart.Cut.Order u F) (mark : Marked (cfg n z) u.chunk q)
   (space : 2^(n*d) ≤ N) (hm : 0<m)
   (a : Cut.Script (LiveChart.layout o I z) (jobs.map Job.batch)) (e : Addresses u I F G)
   (hI : 0 < I)
   (g : Flow (K hm) s (returned jobs (n^50) V) q u.kept)
   (recog : Recognized o (LiveChart.layout o I z) a e)
   (sim : ∀ j (w : Selected 0 j) (y : End u I G),
      g.Simulates I w.val y.val (onRow I u.kept F)
        (physical o (LiveChart.layout o I z) a hm hI j (e j ⟨w,y⟩)))
   (order : m ≤ 2^SmoothOrders.commonBits n) (ha : 38 ≤ α)
   (hy : (Flow.rows I (returned jobs (n^50) V) G).Nodup)
   (wide : ChainRows.Prefix.Machine.width n ≤ Q)
   (sa : Schedule A) (na : sa.entries.Nodup) (p : A → History (jobs.map Job.batch)) (j : A)
   (emb : Cells (padded n d) A (Flow.rows I u.kept F) ↪ S)
   (dst : Cells (reserved n d) A (Flow.rows I u.kept F) ↪ S) :
   letI : DecidableEq (LiveChart.buildChart o (LiveChart.layout o I z) a e hI g recog sim).T :=
     (LiveChart.buildChart o (LiveChart.layout o I z) a e hI g recog sim).eq
   let w := (LiveChart.buildChart o (LiveChart.layout o I z) a e hI g recog sim).proof
   let k := suffix_schedule n d w.r sa
   let src := imageRows k w.rows
   let addr := (ChainRows.Prefix.Machine.Space.fit w.enough).trans emb
   let query := chartRow (LiveChart.Cost.fit u mark space) o mark src addr w.ws.length
   let issued := (w.active u.hn u.hd order ha nd hy wide sa na p j emb dst).2.val
   (∀ i, (query i).out.map Fraction.read = grades issued i) ∧
     all.total (fun i => (query i).fee) ≤ chartFee N B :=
  active_grades all nd size o mark space hm
    (LiveChart.buildChart o (LiveChart.layout o I z) a e hI g recog sim).proof
    rfl order ha hy wide sa na p j emb dst
end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
