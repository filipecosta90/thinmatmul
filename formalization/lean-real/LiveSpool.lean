import Adaptive
import LiveWeave

/-! Distribute one chronological deck over the actual list of
windows. Put every window back into its designated block positions. -/
namespace ThinMatmul.LiveChart
open PackedBranch
open IntegralAlgebra
open VectorBranch (On Selected)
open ChainRows.Prefix.Machine
open ReaderPolicy WindowPower
open LiveCap (Site)
open PackedHistory (History)
open MultiTensor (delta)
open scoped Classical
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d s I m : ℕ} {hm : 0 < m}
    {V : Dots} {jobs : List Job} {F G : Shapes s}
    {q : Plan s jobs F G} {u : Site n d s jobs V}

open Cut
open PackedHistory (Batch Rank Policy execute numbers empty)
open ThinMatmul.Dyadic (Pair level)
open RunClock (Counts State)
open ClockPlan (finish)
open Adaptive (cfg)
open ReaderPolicy.DyadicBlock (itinerary)
open BlockVariance (parts)
open Population (ell)
variable {z : Adaptive} {c : Counts} {a : RunClock.Config} {l : List Batch}
  {ps : List (Piece u F)} {p : Piece u F} {o : Cut.Order u F}
open LiveCap (Stamp steps)
open LiveCap.Inventory (Deck glyph stamps)
open BlockVariance (Tuple Move)
open ReaderResidue (Digits)
variable {es ts : List Stamp} {ls : List ℕ} {e : Stamp}


def peel (s : ℕ) (ts : List Stamp) : (es : List Stamp) →
    Deck s (es ++ ts) ≃ Deck s es × Deck s ts
  | [] => ⟨fun x => ((),x),Prod.snd,fun _ => rfl,fun _ => rfl⟩
  | e::es => ((Equiv.refl (Fin s → (glyph e).Slot)).prodCongr
      (peel s ts es)).trans (Equiv.prodAssoc _ _ _).symm

def flat (ps : List (Piece u F)) := ps.flatMap (fun p => stamps n p.1)

def strip (ps : List (Piece u F)) := ps.reverse.flatMap (fun p => Cut.inside u p.1)

theorem list_flat (o : Cut.Order u F) : flat o.seq.reverse = stamps n u.chunk := by
  unfold flat stamps
  have e : (o.seq.map Sigma.fst).flatten = u.chunk := by
    rw [o.cover,BlockVariance.parts_flat (Population.ell_pos n)]
  conv_rhs => rw [← e]
  rw [← LiveCap.merged,← List.map_reverse,List.flatMap_map,List.flatMap_assoc]

theorem list_strip (o : Cut.Order u F) : strip o.seq.reverse = u.word := by
  rw [strip,List.reverse_reverse]
  have e : (o.seq.map Sigma.fst).flatten = u.chunk := by
    rw [o.cover,BlockVariance.parts_flat (Population.ell_pos n)]
  unfold LiveCap.Site.word
  conv_rhs => rw [← e]
  simp only [Cut.inside,Cut.moves,BlockVariance.blockMoves,← List.flatMap_def,
    List.flatMap_assoc]

theorem strip_cons (p : Piece u F) (ps : List (Piece u F)) :
    strip (p::ps) = strip ps ++ Cut.inside u p.1 := by simp [strip]

def spool : (ps : List (Piece u F)) → Deck s (flat ps) ≃ Tuple (strip ps)
  | [] => Equiv.refl Unit
  | p::ps =>
    (peel s (flat ps) (stamps n p.1)).trans
      (((Equiv.prodComm _ _).trans ((spool ps).prodCongr ((grid p).trans p.2.localOrder))).trans
        ((combine _ _).trans (castOrder (strip_cons p ps).symm).e))

def ribbon (o : Cut.Order u F) : Deck s (stamps n u.chunk) ≃ Tuple u.word :=
  ((Equiv.cast (congrArg (Deck s) (list_flat o).symm)).trans
    (spool o.seq.reverse)).trans (castOrder (list_strip o)).e

def localize : (ps : List (Piece u F)) → Deck s (flat ps) → (p : Piece u F) →
    Option (Deck s (stamps n p.1))
  | [],_,_ => none
  | r::ps,w,p =>
    let d := peel s (flat ps) (stamps n r.1) w
    if e : r = p then some (e ▸ d.1) else localize ps d.2 p

theorem spool_cons (p : Piece u F) (ps : List (Piece u F)) (w : Deck s (flat (p::ps))) :
    let d := peel s (flat ps) (stamps n p.1) w
    serial _ (spool (p::ps) w) =
      serial _ (spool ps d.2) ++ serial _ (p.2.localOrder (grid p d.1)) := by
  rw [spool]
  exact ((castOrder (strip_cons p ps).symm).list _).trans (serial_append ..)

end
end ThinMatmul.LiveChart
