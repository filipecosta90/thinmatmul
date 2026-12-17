import Adaptive
import ChainRouteOnly
import ChainRouteCoincide

/-! The physical table at every cut has no collisions. A point
determines the raw coordinates, and the converse uses invertibility
of the monomial residue map. -/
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

open WindowShear (coordLabels)
private theorem digits_same {b : ℕ} (ds : List ℕ) (hn : 2 ≤ n) (hr : 2^b ≤ n)
    (ps : List (Shape n)) (r : Residues.Keys ps)
    (x y : Space (Dual.make (E m) b ds hn hr (Residues.shapes ps r)))
    (eq : (box (Dual.alphabet b ds hr) ps ((Residues.split (E m) b ds hn hr ps).put r x)).1 =
      (box (Dual.alphabet b ds hr) ps ((Residues.split (E m) b ds hn hr ps).put r y)).1) :
    coordLabels (roots (Dual.make (E m) b ds hn hr (Residues.shapes ps r))) x =
      coordLabels (roots _) y := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    let D := Dual.alphabet b ds hr
    have first := (combine D.moves (bundle D ps)).injective eq
    obtain ⟨head,tail⟩ := Prod.mk.inj first
    exact Prod.ext ((labels D).injective head) (ih r.2 x.2 y.2 tail)

variable {T m} {t : ℕ} {L L' : p.2.Local} {D D' : Deck s (stamps n p.1)}
    {M M' : Fin s → ℕ} {U U' : Bool → Fin s → ℕ}

theorem At.injective (h : T.At m t D M U L) (g : T.At m t D' M' U' L) :
    D = D' ∧ M = M' ∧ U = U' :=
  ⟨(grid p).injective (h.1.symm.trans g.1),Setup.Image.collect (S:=T.readerSetup m _) (x:=((p.2.parts m).get L).2) h.2 g.2 (root_count m _)⟩

theorem At.phase (h : T.At m t D M U L) :
    let a := (p.2.parts m).get L
    let S := T.readerSetup m a.1
    S.Phase (S.canonical T.ranks) T.ranks t a.2 :=
  Setup.Image.phase (S:=T.readerSetup m _) (x:=((p.2.parts m).get L).2) h.2 (root_count m _)

theorem from_key {r : Residues.Keys p.2.ps} {x : Space (readers (p:=p) m r)} :
    T.At m t D M U ((p.2.parts m).put r x) ↔
      (box (Cut.D u p.1) p.2.ps ((p.2.parts m).put r x)).1 = grid p D ∧
      (T.readerSetup m r).Image ((T.readerSetup m r).canonical T.ranks) T.ranks t x M U := by
  unfold At
  rw [(p.2.parts m).left]

theorem at_unique (le : t ≤ (stamps n p.1).length)
    (h : T.At m t D M U L) (g : T.At m t D M U L') : L = L' := by
  have same := T.residue_eq m le le h g (fun _ => rfl)
  have test (r s : Residues.Keys p.2.ps) (x : Space (readers (p:=p) m r))
      (y : Space (readers (p:=p) m s)) (e : (p.2.parts m).put r x = L)
      (e' : (p.2.parts m).put s y = L') (eq : r = s) : L = L' := by
    subst s L L'
    obtain ⟨e₁,h₁⟩ := from_key.mp h
    obtain ⟨e₂,h₂⟩ := from_key.mp g
    exact congrArg ((p.2.parts m).put r)
      (h₁.agree h₂ (root_count m r) (digits_same m _ _ _ p.2.ps r x y (e₁.trans e₂.symm)))
  exact test _ _ _ _ ((p.2.parts m).right L) ((p.2.parts m).right L') same

end
end ThinMatmul.LiveChart.Ticket
