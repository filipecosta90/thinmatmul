import AddressChartIssued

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
open ChainRows.Prefix (Cells more)
open PackedBranch.Parallel (Flow)
open PackedHistory (History Batch)
open SingleRun.Spare (reserved)
open ColumnX (padded)
open Population (ell)
variable [DecidableEq S] [DecidableEq A] {l : List Batch} {ys : List Y} {α : ℕ}

private theorem board_score [DecidableEq X]
   (all : Schedule S)
   (hm : 0 < m)
   (hr : r ≤ reserve n d) (hn : 2 ≤ n)
   (sa : Schedule A) (p : A → History l) {xs : List X}
   (e : Entries p xs ys)
   {ms : List Move} {g : VectorBranch.On xs → ℚ}
   (f : (BlockVariance.Tuple ms × U) ≃ VectorBranch.On xs)
   (eq : g = LiveChart.points f)
   (ws : List (WindowData (E m) n r
     (g ∘ Prod.snd : Board n d r A xs → ℚ)))
   (src : Schedule (Carrier (radius n+1) r (Board n d r A xs)))
   (pos : 0<τ) (wide : ChainRows.Prefix.Machine.width n ≤ Q)
   (emb : Cells (padded n d) A xs ↪ S)
   (dst : Cells (reserved n d) A xs ↪ S)
   (i : S) :
   let addr := (ChainRows.Prefix.Machine.Space.fit hr).trans emb
   let rows := findRows src all addr
   (board (radius n) ws.length (placedRow src addr f i)).out.map Fraction.read =
     grades (issueBoard hm hr hn sa p e ws rows pos wide emb dst) i := by
   subst g
   intro addr rows
   have h := board_ok hm hn f ws pos
     (cellRows (reserved n d) (more p sa) ys) (cellRows (reserved n d) sa xs) rows addr
     dst (ChainRows.Prefix.Machine.Space.entry hr p e) (ChainRows.Prefix.Machine.Space.out hr) wide i
   unfold placedRow at h ⊢
   rw [layout_eq] at h ⊢
   exact h

omit [DecidableEq A] in
private theorem image_nd (k : Schedule A) (nd : k.entries.Nodup)
    (t : Schedule (Carrier h r T)) (nt : t.entries.Nodup) :
    (imageRows k t).entries.Nodup := by
  have unique : Function.Injective
      (fun z : A × Carrier h r T => (z.2.1,z.1,z.2.2)) := by
    rintro ⟨i,a,x⟩ ⟨j,b,y⟩ e
    simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2.1,e.1,e.2.2⟩
  exact List.Nodup.map unique (Dense.distinct_pair k t nd nt)

theorem active_grades (all : Schedule S) (nd : all.entries.Nodup) (size : all.size ≤ B)
   (o : LiveChart.Cut.Order u F) (mark : Marked (cfg n z) u.chunk q)
   (space : 2^(n*d) ≤ N) (hm : 0<m)
   {H : History l → Y → MultiState.Coord I (u.kept 2) (u.kept 1) s → K hm}
   (w : Recipe n d (Flow.rows I u.kept F) ys H)
   (eq : w.g = LiveChart.points (LiveChart.layout o I z))
   (order : m ≤ 2^SmoothOrders.commonBits n) (ha : 38 ≤ α) (hy : ys.Nodup)
   (wide : ChainRows.Prefix.Machine.width n ≤ Q)
   (sa : Schedule A) (na : sa.entries.Nodup) (p : A → History l) (j : A)
   (emb : Cells (padded n d) A (Flow.rows I u.kept F) ↪ S)
   (dst : Cells (reserved n d) A (Flow.rows I u.kept F) ↪ S) :
   let k := suffix_schedule n d w.r sa
   let src := imageRows k w.rows
   let addr := (ChainRows.Prefix.Machine.Space.fit w.enough).trans emb
   let query := chartRow (LiveChart.Cost.fit u mark space) o mark src addr w.ws.length
   let issued := (w.active u.hn u.hd order ha nd hy wide sa na p j emb dst).2.val
   (∀ i, (query i).out.map Fraction.read = grades issued i) ∧
     all.total (fun i => (query i).fee) ≤ chartFee N B := by
   intro k src addr query issued
   have nk := suffix_nd n d w.r sa na
   let R := ChainRows.Prefix.Machine.Space.Suffix n d w.r × A
   let c : R := (⟨0,Nat.pow_pos (Nat.two_pow_pos _)⟩,j)
   let key := fun i : R => p i.2
   let wr := w.ws.map fun W => W ∘ key
   have sr : ∀ W ∈ wr, ∀ i, (W i).reset.moves = (W c).reset.moves := by
     intro W hW i
     obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hW
     exact w.common U hU _ _
   let words := joined c k nk wr sr
   have pos : 0 < 4*ell n := Nat.mul_pos (by decide) (Population.ell_pos n)
   have hn : 2 ≤ n := by have := u.hn; omega
   have num : w.ws.length ≤ 8*n^7 := by
     have el := Population.ell_small (show 257 ≤ n by have := u.hn;omega)
     have big : n ≤ n^7 := (pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
     have := w.few
     omega
   constructor
   · intro i
     have h := board_score all hm w.enough hn sa p (fun i => w.e (p i))
       (LiveChart.layout o I z) eq words src pos wide emb dst i
     have len : words.length = w.ws.length := by simp [words,joined,wr]
     dsimp only at h
     rw [len] at h
     simp only [query,chartRow,describeRow_eq]
     exact h
   · exact actual_table (A:=R) (I:=I) o mark all space src (image_nd k nk _ w.nd)
       addr size w.short num
end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
