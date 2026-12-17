import Adaptive
import ChainRouteInject
import LiveClosed
import LiveSpots

/-! At the last tick the same snapshot is the chart used in the
physical output embedding. The selected local word may differ from
the canonical one on every unused class. -/
namespace ThinMatmul.ReaderPolicy.Setup
open BlockVariance BlockVariance.Reader ReaderResidue
open PackedHistory (History)
noncomputable section
variable {R : Type} [Lean.Grind.CommRing R] {N t s : ℕ} {l : List (Reader R N)}
    {a : Reader R N} {S : Setup l} {i : Cursor a l} {q : Word l}
    {v : History S.batches} {x : Space l} {M : Fin s → ℕ} {U : Bool → Fin s → ℕ}

theorem terminal_station (valid : S.Valid q v) (i : Cursor a l) :
    S.station i (S.canonical v) a.m (i.label q) = S.charts q i := by
  apply Snapshot.agree
  intro j _
  rw [← S.restriction i j (S.canonical v) j _ (Nat.le_refl _),
      ← S.restriction i j q j _ (Nat.le_refl _)]
  exact S.aligned_pick i j _ _ v (S.canonical_valid v q valid) valid _ (S.aligned i j q v valid) j
    (Nat.le_refl _)

theorem Observes.image (time : ∀ {a : Reader R N} (_ : Cursor a l), a.m = t)
    (h : S.Observes v (fun j => Shared.front S.leg j.val S.policy v t) M U x) :
    S.Image (S.canonical v) v t x M U := by
  obtain ⟨p,rfl,rfl,h⟩ := h
  intro a i j pos
  have result := h i j pos
  unfold ReturnedHistory.place land
  rw [Charts.read_land,←time i]
  refine ⟨?_,?_⟩
  · intro k _ f hit read
    exact S.exact_class i k p.word p.history p.valid f ((S.exact_source i k _ _ p.valid f).mpr
      ⟨hit,read⟩)
  dsimp only
  rw [terminal_station p.valid i]
  let z := Charts.get p.word (S.charts p.word) p.point i
  refine ⟨z,rfl,result.1,?_⟩
  intro b
  let first := Shared.front S.leg j.val S.policy p.history t
  have obs := result.2 (first != b)
  change Shape.coord z (first != (first != b)) = U (first != b) j at obs
  rw [show (first != (first != b)) = b by cases first <;> cases b <;> rfl] at obs
  rw [pos,time i]
  exact obs

end
end ThinMatmul.ReaderPolicy.Setup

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

variable {k : ℕ} {A W : Dots} {G : Shapes s} {ts : List Stamp}
    {x : Board s n k (stamps n p.1 ++ ts) A} {y : Board s n k ts W}

theorem close_spots (I : ℕ) (b : Inside z x [] y)
    (ok : T.InPlace b (stamps n p.1).length G)
    (h : Sweep z x (stamps n p.1) T.reader T.ranks y)
    (fresh : ∀ i, (x i).w = baseWidths n s) (size : ∀ i, (G i).x = 2^p.2.base) :
    T.Spots b m (stamps n p.1).length (T.closeWindow I m x y h (T.closed b ok) fresh size) := by
  intro a
  refine ⟨rfl,T.word_closeWindow I m x y h (T.closed b ok) fresh size a,?_⟩
  have obs := T.observe_closeWindow I m x y h (T.closed b ok) fresh size a
  let L := (T.closeWindow I m x y h (T.closed b ok) fresh size a).2
  let r := ((p.2.parts m).get L).1
  have tm : ReaderPolicy.DyadicBlock.ticks (level n) (bandList p.2.base p.1.length) =
      (stamps n p.1).length :=
    ((cfg n z).ticks_exact (b:=level n) (c:=T.c) p.2.base p.1.length).symm.trans T.stamps_length.symm
  have g : (cfg n z).order (b:=level n) p.2.base p.1.length T.state T.ranks =
      fun j : Fin s => front 0 j.val T.reader T.ranks (stamps n p.1).length := by
    unfold RunClock.Config.order
    rw [tm]
    rfl
  dsimp only at obs
  rw [g] at obs
  intro c i j pos
  exact Setup.Observes.image (S:=T.readerSetup m r) (fun i => clock_size m r i) obs i j pos

end
end ThinMatmul.LiveChart.Ticket
