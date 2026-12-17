import PrintShort
import ColumnXProgram

/-! Transport a program to a scheduled array while preserving its checks. -/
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



theorem installRibbon (s : Schedule S) (nd : s.entries.Nodup) (p : Fin N ≃ S)
    {c : Ribbon hm (Fin N) (width n)}
    {g : Program hm n D N} (rc : Replays c g) (small : g.Small (n^29))
    (u : Limit) (ok : g.fs.length ≤ u.steps ∧ budget g.bs ≤ u.grade ∧ exponent g.fs ≤ u.power) :
    (place (placeIn p) c).Rated n D 7 (n^29) s true u ∧
      ∀ (v : S → K hm) i, Layer.run (raw (place (placeIn p) c).fs) v (p i) =
        Layer.run (raw g.fs) (v ∘ p) i := by
  have fd : (Schedule.fin N).entries.Nodup := List.nodup_finRange _
  let f := g.embed (placeIn p) s fd nd
  have bits : f.Small (n^29) := small.embed _ _ _ _
  have a := rc.place (v:=s) (placeIn p) fd nd
  refine ⟨⟨?_,?_,?_,fun _ => ⟨f,a.fs.symm,a.bs,?_⟩⟩,?_⟩
  · rw [a.fs]
    simpa [Graded.embed] using ok.1
  · rw [a.fs]
    simpa [Graded.embed,exponent,Graded.embedStep,Function.comp_def] using ok.2.2
  · rw [a.fs]
    exact bits
  · simpa [f,Graded.embed,budget,Graded.embedBand,Function.comp_def] using ok.2.1
  · rw [a.fs]
    exact fun v i => congrFun (Graded.read (placeIn p) g.fs v) i

end
end ThinMatmul.IntegralAlgebra.ColumnX
