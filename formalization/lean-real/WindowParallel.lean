import WindowInterface
import ChainStageSingle
import ChainActiveRows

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


def RunsParallel (n D C P B : ℕ) (s : Schedule S) (u : Limit)
    (xs : List X) (ys : List Y) (F : History l → Y → X → K hm) :=
  ∀ (A : Type) [DecidableEq A] (sa : Schedule A) (_ : sa.entries.Nodup) (p : A → History l)
    (_ : Cells (padded n D) A xs ↪ S)
    (dst : Cells (reserved n D) A xs ↪ S),
    Σ (src : Cells (reserved n D) (More p) ys ↪ S),
      {code : Ribbon hm S P // code.Rated n D C B s true u ∧
      ∀ (data : S → K hm) i j (w : Selected 0 (p j)) (v : Y → K hm),
        (∀ (r : Selected 0 (p j)) y, data (src (i,⟨j,r⟩,y)) =
          one w r (v y.val)) →
        ∀ x : On xs, Layer.run (raw code.fs) data (dst (i,j,x)) =
          total ys (fun y => v y * F w.val y x.val)}

open PackedBranch (Group Job Plan Pools Pooled Shapes Dots config returned batches finalDots)
variable {t H I : ℕ} {jobs : List Job} {bs : List (List Job)}
  {x : Pools} {F G U : Shapes t} {V : Dots}

def RunsBlock (n D C P B : ℕ) (s : Schedule S) (fee : List Job → Limit)
    (reader : Group.Reader (K hm)) (I : ℕ) (pos : 0 < H) (q : Plan t jobs F G)
    (ok : Pooled jobs H V x) :=
  RunsParallel n D C P B s (fee jobs) ((config I V F).tensor (K hm)).xs
    ((config I (returned jobs H V) G).tensor (K hm)).xs
    (fun w => ((reader.block q I pos ok).run w).maps.left)

def RunsBlocks (n D C P B : ℕ) (s : Schedule S) (fee : List Job → Limit)
    (reader : Group.Reader (K hm)) (I : ℕ) (pos : 0 < H) :
    {bs : List (List Job)} → {V : Dots} → {F G : Shapes t} → Group t H bs V F G → Type 1
  | _,_,_,_,.done => PUnit
  | _,_,_,_,.step q _ ok tail =>
    RunsBlock n D C P B s fee reader I pos q ok × RunsBlocks n D C P B s fee reader I pos tail



end ThinMatmul.ChainRows.Prefix
