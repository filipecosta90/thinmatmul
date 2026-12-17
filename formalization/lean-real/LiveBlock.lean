import LiveGroup
import ChainWindows

/-! Keep the actual plan when descending to a block. An occurrence
of a block is stronger than membership of its list of jobs. -/
namespace ThinMatmul.LiveCap
open Population (ell r ell_lower level_ell)
open ThinMatmul.Dyadic (level)
open SingleRun (Trace mesh)
open PackedBranch (Job Shapes Dots Layouts Pools finalDots loan pools)
open PackedFourier (Ticket)
open BlockVariance (Move blockMoves tuples parts)
noncomputable section

variable {n s : ℕ} {bands pre rest : List ℕ}
  {before after : List (List Job)} {jobs : List Job} {t : Ticket}
open PackedBranch (Group Plan Pooled returned)
open ChainRows (Occurs)
open ChainRows.Prefix (Models)
open ChainRows.Prefix.Machine.Space (ActiveBlock)
open IntegralAlgebra (K)
variable {bs : List (List Job)} {U W F G : Shapes s} {x : Pools} {V D : Dots}
    {m H : ℕ} {hm : 0 < m}

inductive AtBlock (q : Plan s jobs F G) (ok : Pooled jobs H V x) :
    {bs : List (List Job)} → {D : Dots} → {U W : Shapes s} →
      Group s H bs D U W → List (List Job) → List (List Job) → Prop
  | head {bs : List (List Job)} {W : Shapes s}
      (tail : Group s H bs (returned jobs H V) G W) :
      AtBlock q ok (.step q x ok tail) [] bs
  | next {l : List Job} {bs : List (List Job)} {U Y W : Shapes s} {D : Dots}
      {before after : List (List Job)} (u : Plan s l U Y) (y : Pools) (good : Pooled l H D y)
      (tail : Group s H bs (returned l H D) Y W) (mem : AtBlock q ok tail before after) :
      AtBlock q ok (.step u y good tail) (l::before) after

theorem AtBlock.cut {q : Plan s jobs F G} {ok : Pooled jobs H V x}
    {g : Group s H bs D U W} (h : AtBlock q ok g before after) :
    bs = before ++ jobs :: after ∧ V = finalDots H before D := by
  induction h with
  | head => exact ⟨rfl,rfl⟩
  | next _ _ _ _ _ ih => exact ⟨congrArg (_ :: ·) ih.1,ih.2⟩

theorem all_blocks (g : Group s H bs D U W)
    (reader : Group.Reader (K hm)) (d I : ℕ) (pos : 0 < H)
    (build : ∀ {jobs : List Job} {F G : Shapes s} {x : Pools} {V : Dots}
      {before after : List (List Job)} (q : Plan s jobs F G) (ok : Pooled jobs H V x),
      AtBlock q ok g before after → ActiveBlock n d reader I pos q ok) :
    Models n d reader I pos g := by
  induction g with
  | done => trivial
  | step p y good tail ih =>
    rw [ChainRows.Prefix.Models]
    exact ⟨build p good (.head tail), ih (fun q ok h => build q ok (.next p y good tail h))⟩

end
end ThinMatmul.LiveCap
