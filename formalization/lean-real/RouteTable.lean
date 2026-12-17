import Adaptive
import RouteAgree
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

open PackedBranch.Parallel (branchLabel)
open ReaderResidue (label)

theorem read_table (hm : 0 < m)
    (pass : p.2.Pass f) (hI : 0 < I)
    (key : Waiting I x ↪ p.2.Other I)
    (physical : Waiting I x × p.2.Local ↪ First I u.kept F₀)
    (chart : ∀ i l, pass.axis.chart.run (key i,l) = physical (i,l))
    (issued : ∀ i, pass.issued (key i) = T.code)
    (sched : Schedule (First I u.kept F₀))
    (lt : t < (stamps n p.1).length)
    (hit : ideal T.reader T.ranks [] t = some stepInfo)
    (batch : stepInfo.batch = j.batch)
    (roots : stepInfo.roots = a.active.roots.map Fin.val)
    (rank : T.got[t]?.getD [] = (a.active.exchange h).map Fin.val)
    (live : 0 ≠ j.batch.held)
    (shift : j.r = (stamps n p.1)[t].1.h)
    {l l' : p.2.Local} (inp : T.Seen m t D l) (out : T.Seen m (t+1) D' l')
    {Q : Prop} [Decidable Q] (value : K hm)
    (stable : Q ↔ Stable a t (axis j.batch) D D')
    (respect : value ≠ 0 → ∀ i d (hd : 0 < d), d ∣ j.r →
      (branchLabel d (Split.bits a.active h i)).run (label hd (D.M (a.position i))) =
        label hd (D'.M (a.position i)))
    (cell : ∀ {κ : Residues.Keys p.2.ps} {ξ η : Space (readers (p:=p) m κ)},
       T.Project m t D κ ξ → T.Project m (t+1) D' κ η →
       ∀ sl : Slice a h (T.readerSetup m κ) ((T.readerSetup m κ).canonical T.ranks) t η ξ,
         sl.Ledger T.ranks stepInfo D.M D'.M D.U D'.U → (Q ↔ sl.agrees) →
           (extension hm).h.map
            ((T.readerSetup m κ).layer ((T.readerSetup m κ).canonical T.ranks) t (Layer.delta η) ξ) =
              if Q then value else 0) :
    operator hm (pass.run m hI) T.got sched t
      (basis (some (physical (D'.wait,l')))) (physical (D.wait,l)) =
      if Q then value else 0 := by
  by_cases together : D.wait = D'.wait ∧
      ((p.2.parts m).get l).1 = ((p.2.parts m).get l').1
  · obtain ⟨same,k⟩ := together
    obtain ⟨η,ρ,eq⟩ := out.common k
    obtain ⟨sl,ledger⟩ := T.at_slice m _ a h lt hit batch roots rank live inp.project.image ρ.image
    have cond := stable.trans (agrees_iff inp.project ρ hit batch roots sl ledger same).symm
    rw [← same,← eq]
    exact (T.part_entry hm pass hI key physical chart issued sched t D.wait l η).trans
      (cell inp.project ρ sl ledger cond)
  rw [T.part_zero hm pass hI key physical chart sched t D.wait D'.wait l l' (not_and_or.mp together)]
  split
  · rename_i ok
    apply Eq.symm
    apply Classical.byContradiction
    intro nz
    exact together ⟨(stable.mp ok).1,
      residues hit batch roots lt inp out rank live shift (stable.mp ok) (respect nz)⟩
  · rfl

theorem observed {y₀ : Board s n k (es ++ ts) V}
    (b : Inside z x es y₀) (v : First I V F)
    (emb : First I V F ↪ Waiting I x × p.2.Local) (ok : T.Spots b m t emb) :
    (emb v).1 = (b.eyes v).wait ∧ T.Seen m t (b.eyes v) (emb v).2 := by
  refine ⟨(ok v).1,?_⟩
  have eq : (fun (w : Bool) i => if w then ((b.back I F v).2.2.2.1 i).val else
      ((b.back I F v).2.2.1 i).val) = (b.eyes v).U := by
    funext w; cases w <;> rfl
  have hp := (ok v).2
  rw [eq] at hp
  exact hp

theorem isolated {X : Type} (emb : First I V F ↪ X) :
    PackedBranch.Parallel.Physical.Separate (Flow.rows I V F) (Front.address emb) := by
  intro v hv o ho
  refine ⟨hv,ho,?_⟩
  intro w hw hw'
  have eq := (Front.address_val emb ⟨v,hv⟩).symm.trans
    ((ho.trans hw'.symm).trans (Front.address_val emb ⟨w,hw⟩))
  exact congrArg Subtype.val (emb.injective (Option.some.inj eq.symm))

theorem current (b : Inside z x (e::es) y) (lt : b.pre.length < (stamps n p.1).length) :
    (stamps n p.1)[b.pre.length] = e := by
  have mem : (stamps n p.1)[b.pre.length]? = some e := by
    refine (congrArg (fun l : List Stamp => l[b.pre.length]?) b.eq).trans ?_
    simp
  exact Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans mem)

theorem width_axis (b : Inside z x (e::es) y)
    (widths : ∀ w : Bool, (y (if w then 2 else 1)).w = T.widths b.pre.length w)
    (live : 0 ≠ j.batch.held) :
    (y j.batch.held).w = T.widths b.pre.length (axis j.batch) := by
  have ax (i : Fin 3) (h : 0 ≠ i) : (if decide (i = 2) then (2:Fin 3) else 1) = i := by
    fin_cases i <;> first | rfl | exact False.elim (h rfl)
  rw [← widths,axis,ax j.batch.held live]

end
end ThinMatmul.LiveChart.Ticket
