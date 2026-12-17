import Adaptive
import ChainRouteInverse
import LiveArrangeBase
import LiveTerminal
import RouteCoverage
import ChainRoutePass

/-! A full prefix image contains every occupied point in its
residue fibre. This is exactly the support condition needed to rule
out a nonzero coefficient off the scheduled rows. -/
namespace ThinMatmul.LiveChart
open PackedBranch (Job Shapes Dots Plan Layout)
open PackedBranch.Parallel (Method Flow Split)
open IntegralAlgebra (K)
open ThinMatmul.Dyadic (Pair level)
open Adaptive (cfg)
open LiveCap (Site Stamp)
open LiveCap.Inventory
open Cut (Piece)
open PackedHistory (Policy History Batch Rank)
noncomputable section
variable {m n d s k I t : ℕ} {hm : 0 < m} {z : Adaptive}
    {jobs₀ jobs : List Job} {F₀ F G : Shapes s} {A V W : Dots}
    {u : Site n d s jobs₀ A} {p : Piece u F₀} {ps : List (Piece u F₀)}
    {q : Plan s jobs F G} {f : Flow (K hm) s W q V}
    {A₀ : Dots} {e : Stamp} {es ts : List Stamp}
    {x : Board s n k (stamps n p.1 ++ ts) A₀} {y : Board s n k (es ++ ts) V}
    {j : Job} {method : Method (K hm) j}
namespace Ticket
variable (T : Ticket z p) (b : Inside z x es y)
open ReaderPolicy (Setup)
open BlockVariance (Reader)
open BlockVariance.Reader (Space)
open PackedHistory (execute)
open IntegralAlgebra (E)
open Front (address)
attribute [local instance] Lean.Grind.Semiring.natCast

variable {layout : LiveChart.Layout u I F₀} {es' : List Stamp}
    {y' : Board s n k (es' ++ ts) W} {b' : Inside z x es' y'}
    {old : First I V F ↪ Waiting I x × p.2.Local}
    {new : First I W G ↪ Waiting I x × p.2.Local}

private theorem adjust {l : List (Reader (E m) n)} (R S : Setup l) (same : R = S)
    (v : History S.batches) (t : ℕ) (x : Space l)
    (h : S.Phase (S.canonical v) v (t+1) x) :
    ∃ w : History R.batches, execute S.policy v = execute R.policy w ∧
      R.Phase (R.canonical w) w (t+1) x ∧
      ∀ z, R.Phase (R.canonical w) w t z → S.Phase (S.canonical v) v t z := by
  subst R
  exact ⟨v,rfl,h,fun _ h => h⟩

def Recovery (m t : ℕ) : Prop :=
  ∀ (r : ReaderPolicy.Residues.Keys p.2.ps) (v : Space (readers (p:=p) m r)),
    let S := T.readerSetup m r
    S.Phase (S.canonical T.ranks) T.ranks t v →
      ∃ d M U, T.Allowed t d M U ∧ T.At m t d M U ((p.2.parts m).put r v)

theorem covering (ok : T.InPlace b t F) (old_spots : T.Spots b m t old)
    (new_spots : T.Spots b' m (t+1) new)
    (pass : p.2.Pass layout) (hI : 0 < I) (key : Waiting I x ↪ p.2.Other I)
    (physical : Waiting I x × p.2.Local ↪ First I u.kept F₀)
    (chart : ∀ i l, pass.axis.chart.run (key i,l) = physical (i,l))
    (issued : ∀ i, pass.issued (key i) = T.code)
    (recover : T.Recovery m t) :
    Covers (pass.run m hI) T.got t (Flow.rows I V F) (address (old.trans physical))
      (Flow.rows I W G) (address (new.trans physical)) := by
  intro v hv
  let out : First I W G := ⟨v,hv⟩
  let a := (new out).1
  let L := (new out).2
  let i := (p.2.parts m).get L
  let P := pass.run m hI
  let k₀ : P.X := (key a,i.1)
  have e : P.setup k₀ = T.readerSetup m i.1 := by
    change p.2.make m i.1 (pass.issued (key a)) = p.2.make m i.1 T.code
    rw [issued]
  obtain ⟨story,eq,out_ok,restore⟩ := adjust (P.setup k₀) (T.readerSetup m i.1)
    e T.ranks t i.2 (new_spots out).2.phase
  refine ⟨k₀,story,eq,i.2,?_,out_ok,?_⟩
  · have addr := Front.address_val (new.trans physical) out
    refine addr.trans (congrArg some ?_)
    change physical (a,L) = pass.axis.chart.run (key a,(p.2.parts m).put i.1 i.2)
    erw [chart a ((p.2.parts m).put i.1 i.2)]
    exact congrArg (fun x => physical (a,x)) ((p.2.parts m).right L).symm
  intro slot live
  obtain ⟨d,M,U,can,use⟩ := recover _ _ (restore slot live)
  obtain ⟨entry,h⟩ := T.full_at b ok old_spots a can use
  refine ⟨entry.val,entry.property,(Front.address_val (old.trans physical) entry).trans ?_⟩
  change some (physical (old entry)) = some (pass.axis.chart.run (key a,(p.2.parts m).put i.1 slot))
  rw [h]
  exact congrArg some (chart a ((p.2.parts m).put i.1 slot)).symm

theorem covers (ok : T.InPlace b t F) (old_spots : T.Spots b m t old)
    (new_spots : T.Spots b' m (t+1) new)
    (pass : p.2.Pass layout) (hI : 0 < I) (key : Waiting I x ↪ p.2.Other I)
    (physical : Waiting I x × p.2.Local ↪ First I u.kept F₀)
    (chart : ∀ i l, pass.axis.chart.run (key i,l) = physical (i,l))
    (issued : ∀ i, pass.issued (key i) = T.code) :
    Covers (pass.run m hI) T.got t (Flow.rows I V F) (address (old.trans physical))
      (Flow.rows I W G) (address (new.trans physical)) :=
  T.covering b ok old_spots new_spots pass hI key physical chart issued
    (fun r _ h => T.at_of_phase m r (InPlace.bound T b ok) h)

end Ticket
end
end ThinMatmul.LiveChart
