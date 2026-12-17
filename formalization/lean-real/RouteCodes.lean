import Adaptive
import RouteProject
namespace ThinMatmul.LiveChart.Ticket
open PackedBranch (Job Shapes Dots Plan config)
open PackedBranch.Parallel (Method Flow Split)
open PackedBranch.Parallel.Physical (Step basis)
open IntegralAlgebra (K extension)
open ThinMatmul.Dyadic (Pair level)
open Adaptive (cfg)
open LiveCap (Site Stamp)
open LiveCap.Inventory
open Cut (Piece)
open PackedHistory (Policy History Batch Rank)
open ReaderPolicy (ideal)
open scoped Classical
noncomputable section
variable {m n d s k I t : ℕ} {hm : 0 < m} {z : Adaptive}
    {jobs₀ jobs : List Job} {F₀ F G : Shapes s} {A V W : Dots}
    {u : Site n d s jobs₀ A} {p : Piece u F₀} {ps : List (Piece u F₀)}
    {A₀ : Dots} {e : Stamp} {es ts : List Stamp}
    {x : Board s n k (stamps n p.1 ++ ts) A₀} {y : Board s n k ((e::es) ++ ts) V}
    {j : Job} {method : Method (K hm) j}
    {f : Layout u I F₀} {stepInfo : ReaderPolicy.Frame ℕ}
open ReaderPolicy ReaderPolicy.Shared
open ReaderResidue (Digits)
open BlockVariance (Reader)
open BlockVariance.Reader (Space Cursor)
open IntegralAlgebra (E)
variable {D D' : Eyes x I} {T : Ticket z p}
    {κ : Residues.Keys p.2.ps} {ξ η : Space (readers (p:=p) m κ)}
    {a : PackedBranch.Layout s j} {h : Rank j.batch}

variable (π : T.Project m t D κ ξ) (ρ : T.Project m (t+1) D' κ η)
    (hit : ideal T.reader T.ranks [] t = some stepInfo)
    (batch : stepInfo.batch = j.batch)
    (roots : stepInfo.roots = a.active.roots.map Fin.val)
    (sl : Slice a h (T.readerSetup m κ) ((T.readerSetup m κ).canonical T.ranks) t η ξ)
    (ledger : sl.Ledger T.ranks stepInfo D.M D'.M D.U D'.U)
variable {r : Match (cfg n z) e method} {w : Fin s → ℕ}
    {P : Type} {old : Input P method w} {new : Output P a method w h}
    {X Y : Fin j.batch.s → ℕ}
    (lt : t < (stamps n p.1).length)
    (meet : Match (cfg n z) (stamps n p.1)[t] method)
    (width : w = T.widths t (axis j.batch))
    (meas : Measured a method w h old new X Y t D D')

include π ρ hit batch ledger meet width meas in
theorem code_matches (l : Fin j.batch.s) :
    let c := sl.cells l
    c.D.n c.k = method.n ∧
      c.Align (LiveCap.Inventory.active a w l) j.r method.second
        (Y l, Split.bits a.active h l,(new.1.2.2 l).val,(new.2 (a.position l)).val)
        (X l,(old.2.1 (a.position l)).1,(old.2.1 (a.position l)).2.val,(old.2.2 (a.position l)).val) := by
  let root := a.position l
  let i := occurrence (l:=readers (p:=p) m κ) sl.len root
  have pos : i.index = root.val := Cursor.index_fromFin ..
  let v := sl.visit l
  have g := ledger l
  have params := at_params m κ i ⟨t,v.atDigit⟩ lt meet
  have size := T.at_width m κ i root pos v g
  have shift := T.clock_shift m κ lt stepInfo hit i.index
  rw [batch,← width] at size
  have cs := Option.some.inj ((π.at_digit i root pos ⟨t,v.atDigit⟩).symm.trans (meas.pre l))
  have ct := Option.some.inj ((ρ.at_digit i root pos ⟨t,v.atDigit⟩).symm.trans (meas.post l))
  have mono := (g.input.trans (congrFun meas.src l)).symm
  have mono' := (g.output.trans (congrFun meas.dst l)).symm
  have ub := g.pre
  have ua := g.post
  rw [batch] at ub ua
  have oldSlot : token (v.old ⟨t,v.atDigit⟩) = _ :=
    (congrArg (fun d => token (d ⟨t,v.atDigit⟩)) g.old).trans cs
  have newSlot : token (v.new ⟨t,v.atDigit⟩) = _ :=
    (congrArg (fun d => token (d ⟨t,v.atDigit⟩)) g.new).trans ct
  refine ⟨(Prod.mk.inj params).2,(Prod.mk.inj params).1,
    meet.stamp.stride.trans (g.shift.trans shift).symm, size.symm, v.rank,?_,?_⟩
  · exact Prod.ext mono' (Prod.ext (Prod.mk.inj newSlot).1.symm
      (Prod.ext (Prod.mk.inj newSlot).2.symm (ua.trans (meas.exit l)).symm))
  · exact Prod.ext mono (Prod.ext (Prod.mk.inj oldSlot).1.symm
      (Prod.ext (Prod.mk.inj oldSlot).2.symm (ub.trans (meas.enter l)).symm))

end
end ThinMatmul.LiveChart.Ticket
