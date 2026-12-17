import Adaptive
import LiveRowCells

/-! Physical rows of a whole window in an incoming flow. The two
shared indices occur in axis order (dot one, dot two). Only the deck
on the scheduled axis at each stamp contributes to the grade. -/
namespace ThinMatmul.LiveChart
open ThinMatmul.Dyadic (Pair)
open PackedBranch (Job Shapes Dots)
open ReaderPolicy.Residues (Physical)
open ReaderResidue (Digits Shape)
open BlockVariance (Tuple)
open LiveCap (Stamp Site)
open LiveCap.Inventory (Board Waiting Deck Fields baseWidths Current expose stamps shell)
noncomputable section
variable {n d s k I m U L : ℕ} {V A : Dots} {F G : Shapes s}
    {jobs : List Job} {u : Site n d s jobs V} {ls : List ℕ}
    {rs ts : List Stamp} {z : Adaptive} {ps : List (Shape n)}


def zipColumns {B C E H : Type} (s : ℕ) :
    (Fin s → B) × (Fin s → C) × (Fin s → E) × (Fin s → H) ≃ (Fin s → B × C × E × H) where
  toFun x i := (x.1 i,x.2.1 i,x.2.2.1 i,x.2.2.2 i)
  invFun x := (fun i => (x i).1,fun i => (x i).2.1,fun i => (x i).2.2.1,fun i => (x i).2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

namespace Cut
variable (t : Cut u F ls)
    (I : ℕ) (z : Adaptive)
    (x : Board s n k (stamps n ls ++ ts) A)
    (fresh : ∀ i, (x i).w = baseWidths n s)
    (size : ∀ i, (G i).x = 2^(t.base+ls.length))

abbrev Passive (I : ℕ) (x : Board s n k (rs ++ ts) A) := Waiting I x

def columns :
    Current x G ≃ (Fin t.ps.length → WindowCell (D u ls) (n^92) (2^(t.base+ls.length))) :=
  let toDigit := (pack s _).trans
    (Equiv.arrowCongr (Equiv.refl _) (castOrder (ordered_digits u ls)).e)
  let toAxis := fun i => Equiv.piCongrRight (fun j => finCongr (congrFun (fresh i) j))
  let toMonomial := Equiv.piCongrRight (fun j => finCongr (size j))
  (toDigit.prodCongr ((toAxis 1).prodCongr
      ((toAxis 2).prodCongr toMonomial))).trans
    ((zipColumns (B:=Tuple (D u ls).moves) (C:=Fin (n^92)) (E:=Fin (n^92)) (H:=Fin (2^(t.base+ls.length))) s).trans (Equiv.arrowCongr (finCongr t.length.symm) (Equiv.refl _)))

def placeWindow :
    Current x G ≃ t.Local :=
  (t.columns x fresh size).trans (shapeRows _ _ t.row_sizes)

theorem word_placeWindow (y : Current x G) :
    (box (D u ls) t.ps (t.placeWindow x fresh size y)).1 =
      grid (u:=u) (F:=F) ⟨ls,t⟩ y.1 :=
  box_shapeRows _ _ t.row_sizes _

def openWindow :
    First I A G ≃ Passive I x × t.Local :=
  (expose I G z x).trans ((Equiv.refl _).prodCongr (t.placeWindow x fresh size))

def activeDeck {I : ℕ} (y : First I A G) :=
  chooseDeck z s (stamps n ls)
    (shell (x 2) y.val.2.1).2.1 (shell (x 1) y.val.2.2.1).2.1

theorem word_openWindow (y : First I A G) :
    (box (D u ls) t.ps ((t.openWindow I z x fresh size) y).2).1 =
      grid (u:=u) (F:=F) ⟨ls,t⟩ (activeDeck z x y) :=
  t.word_placeWindow x fresh size (expose I G z x y).2

theorem grade_openWindow (y : First I A G) :
    ReaderPolicy.Residues.grade ℝ (D u ls) t.ps ((t.openWindow I z x fresh size) y).2 =
      BlockVariance.center ℝ (bundle (D u ls) t.ps)
        (grid (u:=u) (F:=F) ⟨ls,t⟩ (activeDeck z x y)) := by
  rw [← center_box,word_openWindow]

theorem passive_openWindow (y : First I A G) :
    let a := shell (x 2) y.val.2.1
    let b := shell (x 1) y.val.2.2.1
    ((t.openWindow I z x fresh size) y).1 =
      (y.val.1,a.1,b.1,chooseDeck z s (stamps n ls) b.2.1 a.2.1) := rfl

theorem read_openWindow (y : First I A G) (j : Fin s) :
    readCell (D u ls) t.ps ((t.openWindow I z x fresh size) y).2 (Fin.cast t.length.symm j) =
      ((labels (D u ls)).symm ((castOrder (ordered_digits u ls)).e
          (pack s (stamps n ls) (activeDeck z x y) j)),
        ((shell (x 1) y.val.2.2.1).2.2 j).val,((shell (x 2) y.val.2.1).2.2 j).val,
        y.val.2.2.2 j) :=
  read_shapeRows _ _ t.row_sizes (t.columns x fresh size (expose I G z x y).2) _

theorem word_closed (p : Passive I x) (a : t.Local) :
    grid (u:=u) (F:=F) ⟨ls,t⟩ (activeDeck z x ((t.openWindow I z x fresh size).symm (p,a))) =
      (box (D u ls) t.ps a).1 := by
  rw [← t.word_openWindow I z x fresh size,Equiv.apply_symm_apply]

end Cut

end
end ThinMatmul.LiveChart
