import ResidueFinishXBuild

/-! The ordinals printed for a grid are the positions of the original
output schedule. All denominators and all sparse edges, including
repeated sources, are preserved under this reindexing. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7700
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open PackedRestriction (wires)
open SingleRun (Three radix)
open SmoothOrders (Reserved needed lengthAt commonBits paddedAt)
open PackedHistory (Batch)
open PackedBranch (Shapes)
open PackedFourier (Ticket)
open ColumnX (GridAddr padded grid printProgram makeActual serial mask placeIn)
open IntegralLayers (Factor)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D N b M H p P : ℕ} {B S : Type} {a : Three n D M} {ts : List Ticket}
  {F G : Shapes (2*D)} {w : needed n a.lists → ℕ}
  (b₀ : Prepared n D M a ts F G)
  (res : Reserved n H (lengthAt n a.lists) p m w)
  {l : List Batch} (hl : l ∈ a.lists)
  {hm : 0 < m}

theorem actual_wires {s : Schedule S} [DecidableEq S] (small : m ≤ 2^commonBits n)
    (e : B ≃ Fin b) (src dst : GridAddr B n D (grid n l) (SingleRun.columns (radix n) l) ↪ S)
    (enough : b*padded n D*(wires (grid n l) (SingleRun.columns (radix n) l)).length ≤ s.size)
    (nd : s.entries.Nodup) :
    let tag := serial s nd
    let ls := tickets b₀ res hl small b
    let cs := crtWires b₀ res hl small e (src.trans tag.toEmbedding) (dst.trans tag.toEmbedding)
    Finished res.1 n D ls cs (product m ((padded_group res l hl).P 1) (SingleRun.columns (radix n) l))
      (mask (padded_group res l hl).cap e (dst.trans tag.toEmbedding))
      ((printProgram b₀ res hl small e src dst enough nd).val.fs.map (relist tag)) ∧
    initialCost m n D s.size (SingleRun.columns (radix n) l) b (padded_group res l hl).P +
       totalComponent b₀ res hl small b s.size ≤
      prepPrice m D s.size + expense m n D (ColumnX.count n (paddedAt w) l) s.size := by
  let q := serial s nd
  have v := crt_build b₀ res hl small e (src.trans q.toEmbedding) (dst.trans q.toEmbedding) enough
  refine ⟨?_,v.2⟩
  let z := makeActual b₀ res hl small e (src.trans q.toEmbedding) (dst.trans q.toEmbedding) enough
  have eq : (z.val.fs.map (Graded.embedStep (placeIn q.symm))).map (relist q) = z.val.fs := by
    simp [List.map_map,Function.comp_def,relist_embed]
  exact (congrArg (Finished res.1 n D (tickets b₀ res hl small b)
      (crtWires b₀ res hl small e (src.trans q.toEmbedding) (dst.trans q.toEmbedding))
      (product m ((padded_group res l hl).P 1) (SingleRun.columns (radix n) l))
      (mask (padded_group res l hl).cap e (dst.trans q.toEmbedding))) eq).mpr v.1

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
