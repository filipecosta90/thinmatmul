import Adaptive
import ChainRouteInject

/-! A phase test exhausts the live prefix. Any such position
decodes to a complete tuple of admissible physical coordinates. -/
namespace ThinMatmul.ReaderPolicy.Setup
open BlockVariance BlockVariance.Reader ReaderResidue
open PackedHistory (History)
open WindowShear (coordLabels)
noncomputable section
variable {R : Type} [Lean.Grind.CommRing R] {N t s : ℕ} {l : List (Reader R N)}
    {a : Reader R N} {S : Setup l} {i : Cursor a l} {q : Word l}
    {v : History S.batches} {x : Space l}

theorem Phase.image (h : S.Phase q v t x) (len : l.length = s) :
    ∃ M : Fin s → ℕ, ∃ U : Bool → Fin s → ℕ, S.Image q v t x M U := by
  let i (j : Fin s) := Cursor.fromFin l (Fin.cast len.symm j)
  let p (j : Fin s) := (h (i j)).2.choose
  let a (j : Fin s) := Shared.front S.leg (i j).index S.policy v t
  refine ⟨fun j => (p j).2.2.val.val,fun b j => Shape.coord (p j) (a j != b),?_⟩
  intro r c j eq
  have ii : (i j).index = j.val := Cursor.index_fromFin _ _
  obtain ⟨rfl,rfl⟩ := c.equal (i j) (eq.trans ii.symm)
  refine ⟨(h (i j)).1,p j,(h (i j)).2.choose_spec,rfl,?_⟩
  intro b
  change Shape.coord (p j) b = Shape.coord (p j) (a j != (a j != b))
  rw [show (a j != (a j != b)) = b by cases a j <;> cases b <;> rfl]

theorem Phase.past (h : S.Phase q v t x) (valid : S.Valid q v)
    (timed : S.layout = DyadicBlock.clock l) :
    ∀ j < t, ∀ f, ideal S.policy v [] j = some f → ∀ k, f.reads S.leg k →
      (S.layout.bits (coordLabels (roots l) x) j k = true ↔ k ∈ (PackedHistory.execute S.policy v)[j]?.getD []) := by
  intro j lt f hit k read
  have test (a : Reader R N) (i : Cursor a l) (b : Fin a.m) (r : i.index = k)
      (e : S.layout.time i b = j) :
      ((i.label (coordLabels (roots l) x) b).1 = true ↔ k ∈ (PackedHistory.execute S.policy v)[j]?.getD []) := by
    subst k j
    have early : b.val < t := by rw [timed] at lt; exact lt
    rw [label_at]
    exact (h i).1 b early f hit read
  rw [S.layout.iff_class]
  constructor
  · rintro ⟨a,i,b,r,e,u⟩
    exact (test a i b r e).mp u
  intro inX
  have vis := (branches_iff _ _ _ _ [] 0).mp (S.branches_valid q v valid) j f hit k read
  rw [Nat.zero_add,S.layout.iff_class] at vis
  obtain ⟨a,i,b,r,e,_⟩ := vis.mpr inX
  exact ⟨a,i,b,r,e,(test _ i b r e).mpr inX⟩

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

open WindowShear (coordLabels)
variable {t : ℕ} {L : p.2.Local} {D₀ : Deck s (stamps n p.1)}
    {M : Fin s → ℕ} {U : Bool → Fin s → ℕ} {x : Space (readers (p:=p) m r)}

theorem bounds (le : t ≤ (stamps n p.1).length)
    (h : (T.readerSetup m r).Image ((T.readerSetup m r).canonical T.ranks) T.ranks t x M U) :
    (∀ i, M i < T.span t i) ∧ ∀ b i, U b i < T.widths t b i := by
  suffices ∀ i, M i < T.span t i ∧ ∀ b, U b i < T.widths t b i from
    ⟨fun i => (this i).1,fun b i => (this i).2 b⟩
  intro j
  let i := occurrence (l:=readers (p:=p) m r) (root_count m r) j
  have pos : i.index = j.val := Cursor.index_fromFin _ _
  let S := T.readerSetup m r
  let Q := S.canonical T.ranks
  have time := le.trans (Nat.le_of_eq (clock_size m r i).symm)
  obtain ⟨past,pnt,_,mono,share⟩ := h i j pos
  have e : (S.station i Q t (i.read x).1).now = S.current i Q t :=
    (S.station_now i Q t _ time).trans (S.earlier_current i Q T.ranks t (T.checked m r).1 _ past time)
  refine ⟨?_,fun b => ?_⟩
  · rw [← T.length_at m r i j pos t time,← e,← mono]
    exact pnt.2.2.val.isLt
  have dim := ((T.checked m r).2 i).2 t time b j pos
  rw [← dim,← e]
  let first := front S.leg i.index S.policy T.ranks t
  have w := share (first != b)
  change Shape.coord pnt (first != b) = U (first != (first != b)) j at w
  rw [show (first != (first != b)) = b by cases first <;> cases b <;> rfl] at w
  rw [← w]
  change Shape.coord pnt (first != b) < ((S.station i Q t (i.read x).1).now.orient (first != b)).v
  cases first <;> cases b <;> first | exact pnt.1.isLt | exact pnt.2.1.isLt

theorem at_of_phase (le : t ≤ (stamps n p.1).length)
    (h : (T.readerSetup m r).Phase ((T.readerSetup m r).canonical T.ranks) T.ranks t x) :
    ∃ d₀ M U, T.Allowed t d₀ M U ∧ T.At m t d₀ M U ((p.2.parts m).put r x) := by
  obtain ⟨M,U,im⟩ := h.image (root_count m r)
  let d₀ := (grid p).symm (box (D u p.1) p.2.ps ((p.2.parts m).put r x)).1
  have eq : (box (D u p.1) p.2.ps ((p.2.parts m).put r x)).1 = grid p d₀ :=
    ((grid p).apply_symm_apply _).symm
  refine ⟨d₀,M,U,⟨?_,T.bounds m r le im⟩,from_key.mpr ⟨eq,im⟩⟩
  intro j lt f hit i read
  have e : (T.readerSetup m r).layout.bits (coordLabels (roots _) x) = classes _ d₀ := by
    refine Eq.trans (bits (E m) (by have := u.hn; omega : 2 ≤ n)
      (radius (by have := u.hn; omega : 2 ≤ n)) p.2.ps r x) ?_
    exact (congrArg (raw (D u p.1) p.2.ps) eq).trans
      (funext fun a => funext fun b => grid_flag p d₀ a b)
  rw [← e]
  exact h.past (T.checked m r).1 rfl j lt f hit i read

end
end ThinMatmul.LiveChart.Ticket
