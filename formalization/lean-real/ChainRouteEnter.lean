import Adaptive
import ChainRouteInject
import LiveSpots

/-! At time zero the chart sends every physical monomial and
both shared indices to themselves. -/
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

private theorem measured (ds : List ℕ) {b : ℕ} (hn : 2 ≤ n) (hr : 2^b ≤ n)
    (ps : List (Shape n)) (k : Residues.Keys ps)
    (x : Space (Dual.make (E m) b ds hn hr (Residues.shapes ps k)))
    {a : Reader (E m) n} (i : Cursor a (Dual.make (E m) b ds hn hr (Residues.shapes ps k)))
    (j : Fin ps.length) (pos : i.index = j.val) :
    (readCell (Dual.alphabet b ds hr) ps ((Residues.split (E m) b ds hn hr ps).put k x) j).2 =
      ((i.read x).2.1.val,(i.read x).2.2.1.val,(i.read x).2.2.2.val.val) := by
  induction ps generalizing a with
  | nil => exact Fin.elim0 j
  | cons p ps ih =>
    cases i with
    | here =>
      have e : j = ⟨0,Nat.succ_pos _⟩ := Fin.ext pos.symm
      subst j
      rfl
    | later _ i =>
      change i.index+1 = j.val at pos
      let j' : Fin ps.length := ⟨i.index,Nat.lt_of_succ_lt_succ (Nat.lt_of_le_of_lt (Nat.le_of_eq pos) j.isLt)⟩
      have e : j = j'.succ := Fin.ext pos.symm
      rw [e]
      exact ih k.2 x.2 i j' rfl

variable {I k : ℕ} {A : Dots} {G : Shapes s} {ts : List Stamp}

theorem open_image {a : Reader (E m) n} (i : Cursor a (readers (p:=p) m r))
    (w : Space (readers (p:=p) m r)) (j : Fin s) (pos : i.index = j.val) :
    let S := T.readerSetup m r
    let y := readCell (D u p.1) p.2.ps ((p.2.parts m).put r w)
      (Fin.cast p.2.length.symm j)
    S.Records i (S.canonical T.ranks) T.ranks 0 (i.read w) y.2.2.2
      (fun b => if b then y.2.2.1 else y.2.1) := by
  intro S y
  have eq : y.2 = ((i.read w).2.1.val,(i.read w).2.2.1.val,(i.read w).2.2.2.val.val) :=
    measured m _ _ _ _ r w i _ pos
  refine ⟨fun _ h => (Nat.not_lt_zero _ h).elim,(i.read w).2,rfl,?_,?_⟩
  · exact (Prod.mk.inj (Prod.mk.inj eq).2).2.symm
  intro b
  simp only [Shared.front,List.take_zero,remember_nil]
  cases b
  · exact (Prod.mk.inj eq).1.symm
  · exact (Prod.mk.inj (Prod.mk.inj eq).2).1.symm

theorem at_open (L : p.2.Local) :
    T.At m 0 ((grid p).symm (box (D u p.1) p.2.ps L).1)
      (fun j => (readCell (D u p.1) p.2.ps L (Fin.cast p.2.length.symm j)).2.2.2)
      (fun b j => let y := (readCell (D u p.1) p.2.ps L (Fin.cast p.2.length.symm j)).2
                  if b then y.2.1 else y.1) L := by
  refine ⟨((grid p).apply_symm_apply _).symm,?_⟩
  intro a i j pos
  have e := T.open_image m _ i ((p.2.parts m).get L).2 j pos
  dsimp only at e
  erw [(p.2.parts m).right L] at e
  exact e

theorem open_spots (I : ℕ) (x : Board s n k (stamps n p.1 ++ ts) A)
    (fresh : ∀ i, (x i).w = baseWidths n s) (size : ∀ i, (G i).x = 2^(p.2.base+p.1.length)) :
    T.Spots (Inside.initial z x) m 0 (p.2.openWindow I z x fresh size).toEmbedding := by
  intro v
  refine ⟨rfl,?_⟩
  have h := T.at_open m (p.2.openWindow I z x fresh size v).2
  simp only [p.2.read_openWindow,p.2.word_openWindow] at h
  erw [(grid p).symm_apply_apply (activeDeck z x v)] at h
  exact h

end
end ThinMatmul.LiveChart.Ticket
