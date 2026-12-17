import Adaptive
import ChainRouteTiming

/-! Apply the exact per-job ledger to the scheduled physical part. -/
namespace ThinMatmul.LiveChart.Ticket
open PackedBranch (Job Dots Shapes)
open ThinMatmul.Dyadic (Pair level)
open LiveCap (Site Stamp steps)
open LiveCap.Inventory
open Adaptive (cfg)
open ReaderPolicy ReaderPolicy.DyadicBlock ReaderPolicy.Shared
open ReaderResidue (Shape)
open BlockVariance BlockVariance.Reader
open IntegralAlgebra (E)
open Cut
noncomputable section
variable {n d s m : ℕ} {V : Dots} {jobs : List Job} {F : Shapes s}
    {u : Site n d s jobs V} {z : Adaptive} {p : Piece u F}
    (T : Ticket z p) (m : ℕ) (r : Residues.Keys p.2.ps)

open PackedHistory (Rank)
variable {j : Job} {t : ℕ} {M M' : Fin s → ℕ} {U U' : Bool → Fin s → ℕ}
    {x y : Space (readers (p:=p) m r)} {f : Frame ℕ}

theorem at_slice (α : PackedBranch.Layout s j) (h : Rank j.batch)
    (lt : t < (stamps n p.1).length)
    (hit : ideal T.reader T.ranks [] t = some f) (batch : f.batch = j.batch)
    (roots : f.roots = α.active.roots.map Fin.val)
    (rank : T.got[t]?.getD [] = (α.active.exchange h).map Fin.val)
    (live : 0 ≠ j.batch.held)
    (inp : (T.readerSetup m r).Image ((T.readerSetup m r).canonical T.ranks) T.ranks t y M U)
    (out : (T.readerSetup m r).Image ((T.readerSetup m r).canonical T.ranks) T.ranks (t+1) x M' U') :
    ∃ w : Slice α h (T.readerSetup m r) ((T.readerSetup m r).canonical T.ranks) t x y,
      w.Ledger T.ranks f M M' U U' := by
  exact slice_exact α h (T.checked m r).1 rfl rfl rfl (root_count m r)
    (fun i => (clock_size m r i).symm ▸ lt) hit batch roots rank live
    (fun i k => (T.checked m r).2 i |>.1 k f) inp out

theorem at_width {a : Reader (E m) n} (i : Cursor a (readers (p:=p) m r))
    (root : Fin s) (pos : i.index = root.val)
    {bit : Bool} (w : Visit (T.readerSetup m r) ((T.readerSetup m r).canonical T.ranks) x y t i bit)
    {M₀ M₁ : ℕ} {V₀ V₁ : Bool → ℕ} (ledger : w.Ledger T.ranks f M₀ M₁ V₀ V₁) :
    w.choice.toChoice.activeSize = T.widths t (axis f.batch) root := by
  change (w.choice.base.orient w.choice.other).v = _
  rw [ledger.base,ledger.swap]
  exact ((T.checked m r).2 i).2 t (Nat.le_of_lt w.atDigit) (axis f.batch) root pos

theorem at_params {a : Reader (E m) n} (i : Cursor a (readers (p:=p) m r))
    (k : Fin a.m) (h : k.val < (stamps n p.1).length)
    {j : Job} {m' : ℕ} {hm : 0 < m'} {v : PackedBranch.Parallel.Method (IntegralAlgebra.K hm) j}
    (matchStep : Match (cfg n z) (stamps n p.1)[k.val] v) :
    (a.D.second k,a.D.n k) = (v.second,v.n) := by
  rw [clock_digits m r i k h]
  apply Prod.ext matchStep.second.symm
  have pos := matchStep.stamp.valid.1
  rw [matchStep.parameter]; unfold glyph BlockVariance.Move.n; dsimp; omega

end
end ThinMatmul.LiveChart.Ticket
