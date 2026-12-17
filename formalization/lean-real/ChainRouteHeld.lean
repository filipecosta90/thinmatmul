import Adaptive
import ChainRouteUnused
import ChainRouteInject
import LivePartEntry

/-! For a batch held by X, all X addresses stay in place. The
physical operator equals the identity on every occupied input. -/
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

open PackedBranch.Parallel.Physical (basis)
open IntegralAlgebra (K extension)
open scoped Classical
variable {I t : ℕ} {info : Frame ℕ} {D : Deck s (stamps n p.1)} {L : p.2.Local}
    {M : Fin s → ℕ} {U : Bool → Fin s → ℕ}

theorem previous (hit : ideal T.reader T.ranks [] t = some info) (held : info.batch.held = 0)
    (h : T.At m (t+1) D M U L) : T.At m t D M U L := by
  refine ⟨h.1,?_⟩
  intro a i j pos
  exact Setup.step_idle (T.checked m _).1 rfl hit (fun read => read.1 held.symm) (h.2 i j pos)

variable {lay : Layout u I F} {α : Type}

theorem part_fixed {hm : 0 < m} (pass : p.2.Pass lay) (hI : 0 < I)
    (key : α ↪ p.2.Other I) (physical : α × p.2.Local ↪ First I u.kept F)
    (chart : ∀ i l, pass.axis.chart.run (key i,l) = physical (i,l))
    (issued : ∀ i, pass.issued (key i) = T.code)
    (sched : Schedule (First I u.kept F)) (hit : ideal T.reader T.ranks [] t = some info)
    (held : info.batch.held = 0) (inp : T.At m t D M U L)
    (i i' : α) (L' : p.2.Local) :
    operator hm (pass.run m hI) T.got sched t
      (basis (some (physical (i',L')))) (physical (i,L)) =
      basis (K:=K hm) (some (physical (i',L'))) (physical (i,L)) := by
  by_cases same : i = i' ∧ ((p.2.parts m).get L).1 = ((p.2.parts m).get L').1
  · obtain ⟨rfl,eq⟩ := same
    let r := ((p.2.parts m).get L).1
    obtain ⟨x,rfl⟩ : ∃ x, (p.2.parts m).put r x = L' := by
      unfold r
      rw [eq]
      exact ⟨_,(p.2.parts m).right L'⟩
    rw [T.part_entry hm pass hI key physical chart issued sched t i L x]
    have h := T.held m r hit held (y:=((p.2.parts m).get L).2)
      (M:=M) (U:=U) (fun i j pos => inp.2 i j pos) x
    rw [h]
    by_cases e : ((p.2.parts m).get L).2 = x
    · subst x
      erw [(p.2.parts m).right L,Layer.delta,ite_eq_left rfl,basis,ite_eq_left rfl]
      exact (extension hm).h.one
    · rw [Layer.delta,ite_eq_right e,(extension hm).h.zero,basis,ite_eq_right]
      intro eq
      have lbl := (Prod.mk.inj (physical.injective (Option.some.inj eq))).2
      have seen := congrArg (p.2.parts m).get lbl
      rw [(p.2.parts m).left] at seen
      exact e (eq_of_heq (Sigma.mk.inj seen).2).symm
  rw [T.part_zero hm pass hI key physical chart sched t i i' L L' (not_and_or.mp same)]
  refine (ite_eq_right ?_).symm
  intro eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (physical.injective (Option.some.inj eq))
  exact same ⟨rfl,rfl⟩

end
end ThinMatmul.LiveChart.Ticket
