import WindowSingle
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
namespace ThinMatmul.ChainRows.Prefix
open IntegralAlgebra
open IntegralAlgebra.VectorBranch (Fixed Selected On fixed_cut cut_inj)
open PackedHistory (History Batch)
open PackedBranch (cut)
open IntegralLayers (raw)
open Panel (total total_congr)
open SingleRun.Spare (reserved)
open ColumnX (padded)
variable {m n D C P B d : ℕ} {hm : 0 < m} {l r : List Batch}
  {A S X Y Z : Type} {xs : List X} {ys : List Y} {zs : List Z}
  {s : Schedule S} {u v : Limit}

open PackedBranch (Group Job Plan Pools Pooled Shapes Dots config returned batches finalDots)
open LiveCap.Computed
variable {t H I : ℕ} {jobs : List Job} {bs : List (List Job)}
    {x : Pools} {F G U : Shapes t} {V : Dots}

attribute [local csimp] settle_eq Storage.returned_compiled

private instance (I : ℕ) (V : Dots) (U : Shapes t) :
    DecidableEq ((config I V U).tensor (K hm)).X :=
  inferInstanceAs (DecidableEq (MultiState.Coord I (V 2) (V 1) t))

def RunsBlocks.selected {fee : List Job → Limit} (pick : PackedBranch.Parallel.Flow.Crop.Selector (K hm))
    {pos : 0 < H} : {bs : List (List Job)} → {V : Dots} → {F G : Shapes t} →
    (g : Group t H bs V F G) → RunsBlocks n D C P B s fee (PackedBranch.Parallel.Flow.Crop.reader pick) I pos g →
    RunsParallel n D C P B s (bill fee bs) ((config I V F).tensor (K hm)).xs
      ((config I (finalDots H bs V) G).tensor (K hm)).xs
      (fun w => ((g.read (K hm) (PackedBranch.Parallel.Flow.Crop.reader pick) I pos).run w).maps.left)
  | _,_,_,_,@Group.done _ _ V F,_ => by
    rw [Group.read]
    refine cast ?_ (laneId (n:=n) (D:=D) (C:=C) (P:=P) (B:=B) (hm:=hm) (s:=s)
      (MultiState.Config.distinct (K:=K hm) (config I V F)).1)
    congr 1
    funext _ _ _
    simp [PackedRestriction.Tree.leaf, MultiTensor.Restriction.pass, MultiTensor.route, MultiTensor.delta]
  | _,_,_,_,.step q _ h tail,ok => by
    rw [Group.read]
    rw [RunsBlocks] at ok
    exact RunsParallel.append ok.1 (RunsBlocks.selected pick tail ok.2) (block_room hm q I pos h)

end ThinMatmul.ChainRows.Prefix

namespace ThinMatmul.ChainRows
open IntegralAlgebra
open PackedRestriction (Slot Dimensions Wire wires tags tags_nd box)
open PackedReserve (Within)
open PackedHistory (Batch all)
open PackedFourier (Ticket auxOn played)
open PackedBranch (Shapes Dots Job Group batches config times volume finalDots)
open SingleRun (Three columns radix)
open SingleRun.Spare (reserved)
open SmoothOrders (Reserved needed lengthAt paddedAt commonBits)
open IntegralAlgebra.ColumnX (grid padded)
open IntegralAlgebra.BodyColumns (Grid)
open Body (wiresOf staged)
open PackedDigit (cross cross_length)
open MultiState (schedule schedule_nd Shape)

variable {m n D I Q t H M p s : ℕ} {hm : 0 < m}
  {a : Three n D M} {ts : List Ticket} {F G : Shapes (2*D)} {w : needed n a.lists → ℕ}
  (b₀ : Prepared n D M a ts F G)
  (res : Reserved n H (lengthAt n a.lists) p m w)
  {bs : List (List Job)} {V : Dots} {U W : Shapes t}
  (g : Group t s bs V U W) (pos : 0 < s)
  (hl : batches bs ∈ a.lists) (small : m ≤ 2^commonBits n)
  (pick : PackedBranch.Parallel.Flow.Crop.Selector (K res.1))


attribute [local csimp] Prefix.settle_eq LiveCap.Computed.Storage.returned_compiled
set_option maxRecDepth 3500 in
set_option maxHeartbeats 1500000 in
@[macro_inline] def Prefix.fromChoice {P : ℕ} (r : Arrays (K res.1)) [DecidableEq r.X] (hr : r.h = reserved n D)
    (I : ℕ) (fee : List Job → Limit) (cost : Limit)
    (enough : Prefix.Within fee bs cost)
    (ok : Prefix.RunsBlocks n D 7 P (n^29) r.sx fee (PackedBranch.Parallel.Flow.Crop.reader pick) (quotient n I bs) pos g) :
    xRuns b₀ res g pos hl small (PackedBranch.Parallel.Flow.Crop.reader pick) r I cost P := by
  unfold xRuns
  intro l d L J ys
  dsimp only
  intro u room _
  rw [hr]
  intro dst q
  letI : DecidableEq {x // x ∈ schedule I (V 2) (V 1) (Shape.x ∘ U)} :=
    fun x y => decidable_of_iff (x.val = y.val) Subtype.ext_iff.symm
  let addr : Ports (padded n D*u) (schedule I (V 2) (V 1) (Shape.x ∘ U)) r.X :=
    serial ((Schedule.fin _).pair (keys _)) r.sx ⟨place _ r.sx r.dx room⟩
  let dst0 := subarray (R:=grid n l) (d:=d) (tags (radix n) l) addr
  let run := (RunsBlocks.selected pick g ok).stages _ (placeX b₀ res hl) (placeX_eq b₀ res hl small)
    (SingleRun.columns_spec.mpr le_rfl) (SingleRun.radix_size n).1 dst0 dst q
  have code := run.property.1
  refine ⟨run.val,⟨code.depth.trans enough.1,code.power.trans enough.2.2,code.bits,?_⟩,run.property.2⟩
  intro e
  obtain ⟨q,hq,rq,le⟩ := code.grade e
  exact ⟨q,hq,rq,le.trans enough.2.1⟩
end ThinMatmul.ChainRows
