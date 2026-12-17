import WindowAppend
import ClockArchive
set_option maxHeartbeats 500000
set_option maxRecDepth 4200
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

def settle (H : ℕ) : List (List Job) → Dots → Dots
  | [],V => V
  | l::bs,V => settle H bs (returnedDims l H V)

theorem settle_eq : finalDots = settle := by
  funext H bs V
  induction bs generalizing V with
  | nil => rfl
  | cons l bs ih => rw [finalDots,settle,ih,dims_eq]

attribute [local csimp] settle_eq Storage.returned_compiled

private instance (I : ℕ) (V : Dots) (U : Shapes t) :
    DecidableEq ((config I V U).tensor (K hm)).X :=
  inferInstanceAs (DecidableEq (MultiState.Coord I (V 2) (V 1) t))

def RunsBlocks.group {fee : List Job → Limit} {reader : Group.Reader (K hm)}
    {pos : 0 < H} : {bs : List (List Job)} → {V : Dots} → {F G : Shapes t} →
    (g : Group t H bs V F G) → RunsBlocks n D C P B s fee reader I pos g →
    RunsParallel n D C P B s (bill fee bs) ((config I V F).tensor (K hm)).xs
      ((config I (finalDots H bs V) G).tensor (K hm)).xs
      (fun w => ((g.read (K hm) reader I pos).run w).maps.left)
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
    exact RunsParallel.append ok.1 (RunsBlocks.group tail ok.2) (block_room hm q I pos h)

end ThinMatmul.ChainRows.Prefix
