import Adaptive
import RouteCoverage
import ChainRouteActual
import LiveBridge

/-! Read an entry of a time layer at the specified outside address
and monomial residue. Distinct outer addresses or residues have
zero coefficient. -/
namespace ThinMatmul.LiveChart
open PackedBranch (Job Shapes Dots Plan)
open PackedBranch.Parallel (Method Flow)
open PackedBranch.Parallel.Physical (Step)
open PackedBranch.Parallel.Test (entry)
open IntegralAlgebra (K)
open ThinMatmul.Dyadic (Pair)
open Adaptive (cfg)
open LiveCap (Site Stamp)
open LiveCap.Inventory
open Cut (Piece)
open PackedHistory (Policy History Batch Rank execute)
open ReaderPolicy (ideal Frame)
open ReaderPolicy.Shared (ranks)
open Front (address)
open scoped Classical
noncomputable section
variable {m n d s k I t : ℕ} {hm : 0 < m} {z : Adaptive}
    {jobs₀ jobs jobs' : List Job} {F₀ F G F' : Shapes s} {A V W U : Dots}
    {u : Site n d s jobs₀ A} {p : Piece u F₀}
    {q : Plan s jobs F G} {q' : Plan s jobs' F' G}
    {f : Flow (K hm) s W q V} {g : Flow (K hm) s W q' U}
    {A₀ : Dots} {e : Stamp} {es ts : List Stamp}
    {x : Board s n k (stamps n p.1 ++ ts) A₀} {y : Board s n k (es ++ ts) V}
    {y₀ : Board s n k ((e::es) ++ ts) V}
    {sink : Board s n k ts U}
    {j : Job} {method : Method (K hm) j} {bs : List Batch} {P : Policy ℕ bs}
    {v : History bs} {lay : Layout u I F₀}
namespace Ticket
open IntegralAlgebra (E extension)
open BlockVariance.Reader (Space)
open PackedBranch.Parallel.Physical (basis)
variable {α : Type} (T : Ticket z p) (hm : 0 < m)

variable (pass : p.2.Pass lay) (hI : 0 < I)
    (key : α ↪ p.2.Other I) (physical : α × p.2.Local ↪ First I u.kept F₀)
    (chart : ∀ i l, pass.axis.chart.run (key i,l) = physical (i,l))
    (issued : ∀ i, pass.issued (key i) = T.code)
    (sched : Schedule (First I u.kept F₀)) (t : ℕ)

include chart issued in
theorem part_entry (i : α) (l : p.2.Local)
    (xo : Space (readers (p:=p) m ((p.2.parts m).get l).1)) :
    let k := ((p.2.parts m).get l).1
    let S := T.readerSetup m k
    let xi := ((p.2.parts m).get l).2
    operator hm (pass.run m hI) T.got sched t
      (basis (some (physical (i,(p.2.parts m).put k xo)))) (physical (i,l)) =
      (extension hm).h.map (S.layer (S.canonical T.ranks) t (Layer.delta xo) xi) := by
  let k := ((p.2.parts m).get l).1
  let xi := ((p.2.parts m).get l).2
  let W := pass.run m hI
  let j : W.X := (key i,k)
  have aux (c : Cut.Code s) (eq : c = T.code) :
      ∃ w : p.2.story c, T.got = execute (p.2.policy c) w ∧
      let S := p.2.make m k c
      S.layer (S.canonical w) t (Layer.delta xo) xi =
        (T.readerSetup m k).layer ((T.readerSetup m k).canonical T.ranks) t (Layer.delta xo) xi := by
    subst c
    exact ⟨T.ranks,rfl,rfl⟩
  obtain ⟨w,code,h⟩ := aux _ (issued i)
  have hit : W.part.put j xi = physical (i,l) :=
    (congrArg (fun y => pass.axis.chart.run (key i,y)) ((p.2.parts m).right l)).trans (chart i l)
  dsimp only
  rw [← hit,← chart i ((p.2.parts m).put k xo),code]
  exact (operator_entry hm W sched t j w xo xi).trans (congrArg (extension hm).h.map h)

include chart in
theorem part_zero (i i' : α) (l l' : p.2.Local)
    (ne : i ≠ i' ∨ ((p.2.parts m).get l).1 ≠ ((p.2.parts m).get l').1) :
    operator hm (pass.run m hI) T.got sched t
      (basis (some (physical (i',l')))) (physical (i,l)) = 0 := by
  let W := pass.run m hI
  let j := fun (a : α) (x : p.2.Local) => ((key a,((p.2.parts m).get x).1) : W.X)
  have miss : j i' l' ≠ j i l := by
    intro eq
    rcases ne with h|h
    · exact h (key.injective (congrArg Prod.fst eq.symm))
    · exact h (congrArg Prod.snd eq.symm)
  have hit (a : α) (x : p.2.Local) :
      W.part.put (j a x) ((p.2.parts m).get x).2 = physical (a,x) :=
    (congrArg (fun y => pass.axis.chart.run (key a,y)) ((p.2.parts m).right x)).trans (chart a x)
  rw [← hit,← hit i l]
  exact operator_off hm W T.got sched t _ _ miss _ _

end Ticket
end
end ThinMatmul.LiveChart
