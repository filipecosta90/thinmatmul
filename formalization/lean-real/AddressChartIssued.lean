import AddressChartPath
import PrintBranch
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 320000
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

open ChainRows.Prefix (Cells more)
open PackedBranch.Parallel (Flow)
open PackedHistory (History Batch)
open SingleRun.Spare (reserved)
open ColumnX (padded)
open Population (ell)
variable [DecidableEq S] [DecidableEq A] {l : List Batch} {ys : List Y}

theorem issue_grades (all : Schedule S) (nd : all.entries.Nodup) (size : all.size ≤ B)
   (o : LiveChart.Cut.Order u F) (mark : Marked (cfg n z) u.chunk q)
   (space : 2^(n*d) ≤ N) (hm : 0<m)
   (hr : s ≤ reserve n d) (sa : Schedule A) (p : A → History l)
   (e : Entries p (Flow.rows I u.kept F) ys)
   (ws : List (WindowData (E m) n s
    (LiveChart.points (LiveChart.layout o I z) ∘ Prod.snd :
      (ChainRows.Prefix.Machine.Space.Suffix n d s × A) × First I u.kept F → ℚ)))
   (few : ws.length ≤ 2*ell n)
   (seed : Schedule (Carrier (radius n+1) s (Board n d s A (Flow.rows I u.kept F))))
   (pos : 0<τ) (wide : ChainRows.Prefix.Machine.width n ≤ Q)
   (emb : Cells (padded n d) A (Flow.rows I u.kept F) ↪ S)
   (dst : Cells (reserved n d) A (Flow.rows I u.kept F) ↪ S) :
   let addr := (ChainRows.Prefix.Machine.Space.fit (A:=A) (xs:=Flow.rows I u.kept F) hr).trans emb
   let rows := findRows seed all addr
   let query := chartRow (LiveChart.Cost.fit u mark space) (I:=I) (A:=ChainRows.Prefix.Machine.Space.Suffix n d s × A) o mark rows addr ws.length
   let issued := issueBoard hm hr (show 2 ≤ n by have:=u.hn;omega) sa p e ws rows pos wide emb dst
   (∀ i, (query i).out.map Fraction.read = grades issued i) ∧
     all.total (fun i => (query i).fee) ≤ chartFee N B := by
   intro addr rows query issued
   have hn : 2 ≤ n := by have := u.hn; omega
   have unique : rows.entries.Nodup := by unfold rows; rw [findRows_eq]; exact pull_nd nd addr
   have num : ws.length ≤ 8*n^7 := by
     have el := Population.ell_small (show 257 ≤ n by have := u.hn;omega)
     have big : n ≤ n^7 := (pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
     omega
   constructor
   · intro i
     exact chartRow_eq (LiveChart.Cost.fit u mark space) (I:=I) (A:=ChainRows.Prefix.Machine.Space.Suffix n d s × A) o mark rows addr hm hn ws pos
       (cellRows (reserved n d) (more p sa) ys) (cellRows (reserved n d) sa (Flow.rows I u.kept F))
       dst (ChainRows.Prefix.Machine.Space.entry hr p e) (ChainRows.Prefix.Machine.Space.out hr) wide i
   · exact actual_table (I:=I) (A:=ChainRows.Prefix.Machine.Space.Suffix n d s × A) o mark all space rows unique addr size (by have:=u.narrow;omega) num
end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
