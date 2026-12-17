import PrintActual
import PrintInstall

/-! Install the matrix columns on the original input and output embeddings. -/
namespace ThinMatmul.IntegralAlgebra.ColumnX
open Initial (radius reserve width)
open SpareCopies
open Population (ell)
open SingleRun.Spare (reserved)
open IntegralLayers (exponent raw)
open Layer (Layout Support)
open WindowPower (budget)
open PackedFourier.X (stripe)
open Initial.Replay
open ChainRows (Ribbon)
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
set_option cleanup.letToHave false
section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D N b k : ℕ} {hm : 0 < m} {B S T : Type}

open PackedRestriction (Wire Dimensions wires wires_nd positions)
open PackedReserve (Within embed embed_inj wires_all)
open BodyColumns (Ready Grid hit)
open BodyColumns.Ready (Room valid)
open PackedFourier (Table)
variable {P A L R : Dimensions} {d C c : ℕ} {q : Table (K hm) P d}


open SmoothOrders (Reserved needed lengthAt commonBits paddedAt)
open SingleRun (Three columns radix calls)
open PackedHistory (Batch)
open PackedBranch (Shapes)
open PackedFourier (Ticket)
variable {M H p : ℕ} {a : Three n D M} {ts : List Ticket}
  {F G : Shapes (2*D)} {w : needed n a.lists → ℕ}
  (b₀ : Prepared n D M a ts F G)
  (res : Reserved n H (lengthAt n a.lists) p m w)
  {l : List Batch} (hl : l ∈ a.lists)

open ChainRows (Limit)
open PackedBranch (batches)



def printProgram [DecidableEq S] (small : m ≤ 2^commonBits n)
    (e : B ≃ Fin b) (src dst : GridAddr B n D (grid n l) (columns (radix n) l) ↪ S)
    {s : Schedule S} (enough : b*padded n D*(wires (grid n l) (columns (radix n) l)).length ≤ s.size)
    (nd : s.entries.Nodup) :
    let z := (BodyColumns.actual b₀ res hl small).left (BodyColumns.room res hl)
      (padded_group res l hl).cap
    {g : Ribbon res.1 S (width n) // g.Rated n D 7 (n^29) s true (due n D (paddedAt w) l) ∧
      ∀ (v : S → K res.1) (a : B) (j : Fin (reserved n D)) (data : PackedRestriction.Slot → K res.1),
        (∀ t, v (src (a,j,t)) = z.load data t) →
        ∀ t, Layer.run (raw g.fs) v (dst (a,j,t)) =
          Layer.run (raw z.fs) (z.load data) t} := by
  let q := (serial s nd).symm
  let a := makeActual b₀ res hl small e
    (src.trans q.symm.toEmbedding) (dst.trans q.symm.toEmbedding) enough
  refine ⟨place (placeIn q) a.val,?_⟩
  obtain ⟨t,g,p,c,r⟩ := a.property
  obtain ⟨y,eval⟩ := installRibbon s nd q p c.2.2.2.2 _ (c.le (positive b₀))
  refine ⟨y,?_⟩
  intro v i j data h t
  have le := r (v ∘ q) i j data (by
    intro u
    change v (q (q.symm (src (i,j,u)))) = _
    rw [q.apply_symm_apply]
    exact h u) t
  have ok := eval v (q.symm (dst (i,j,t)))
  rw [q.apply_symm_apply] at ok
  exact ok.trans le

end
end ThinMatmul.IntegralAlgebra.ColumnX
