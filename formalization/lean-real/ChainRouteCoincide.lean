import Adaptive
import ChainRouteKeys

/-! On an ordinary split the monomial's residue is preserved, and
on an exchange it is reversed. The physical key therefore stays
fixed, for every chosen rank and all intermediate coordinates. -/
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

open ReaderResidue (label stride_pos)
variable {t : ℕ} {L L' : p.2.Local} {D D' : Deck s (stamps n p.1)}
    {M M' : Fin s → ℕ} {U U' : Bool → Fin s → ℕ}

theorem residue_eq {t' : ℕ} (le : t ≤ (stamps n p.1).length)
    (le' : t' ≤ (stamps n p.1).length)
    (inp : T.At m t D M U L) (out : T.At m t' D' M' U' L')
    (same : ∀ i, T.seedAt t M i = T.seedAt t' M' i) :
    ((p.2.parts m).get L).1 = ((p.2.parts m).get L').1 := by
  apply keys_ext
  rw [T.residue_data m _ le inp.2,T.residue_data m _ le' out.2,funext same]

theorem same_residue (lt : t < (stamps n p.1).length)
    (inp : T.At m t D M U L) (out : T.At m (t+1) D' M' U' L')
    (same : ∀ i, label (stride_pos (level n) p.2.base) (M' i) =
      if choice 0 T.reader T.ranks i.val t = some true then
        (label (stride_pos (level n) p.2.base) (M i)).rev
      else label (stride_pos (level n) p.2.base) (M i)) :
    ((p.2.parts m).get L).1 = ((p.2.parts m).get L').1 := by
  apply T.residue_eq m (Nat.le_of_lt lt) lt inp out
  intro i
  rw [seedAt,seedAt,twists,same]
  split
  · simp [ReaderResidue.Relabel.thenDo,ReaderResidue.Relabel.reverse]
  rfl

end
end ThinMatmul.LiveChart.Ticket
