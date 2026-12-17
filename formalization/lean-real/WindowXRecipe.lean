import PrintParallel
import SeedTrimmed
import WindowRetain
import ClockArchive
import WindowAssemble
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


namespace Machine.Space
open PackedBranch (Group Plan Shapes Job Dots Pooled Pools config returned)
open SmoothOrders (commonBits)
open LiveCap.Computed
attribute [local csimp] Storage.returned_compiled
variable {t H I : ℕ} {jobs : List Job} {U V : Shapes t} {x : Pools} {d : Dots}
@[macro_inline] def fromRecipe [DecidableEq S] {reader : Group.Reader (K hm)}
    {pos : 0 < H} {q : Plan t jobs U V} {ok : Pooled jobs H d x}
    (hn : 513 ≤ n) (hd : D ≤ n^5) (order : m ≤ 2^commonBits n)
    (hs : s.entries.Nodup) (wide : width n ≤ P)
    (v : TrimmedBlock n D reader I pos q ok) :
    RunsBlock n D 7 P (n^29) s (blockLimit n 39) reader I pos q ok := by
  letI : DecidableEq ((config I (returned jobs H d) V).tensor (K hm)).X :=
    inferInstanceAs (DecidableEq (MultiState.Coord I (returned jobs H d 2) (returned jobs H d 1) t))
  exact activeBlock v.e (fun w y z => slice_eq v.e _ w y.val z) v.zero
    (v.proof.parallel hn hd order le_rfl hs (MultiState.Config.distinct _).1 wide v.proof.model.room) hn
end Machine.Space
end ThinMatmul.ChainRows.Prefix
