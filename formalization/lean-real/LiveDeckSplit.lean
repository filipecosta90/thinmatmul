import Adaptive
import LiveOpenWindow

/-! A fresh chart reads a prefix of the remaining selected labels.
Its suffix is determined by the passive coordinates alone. -/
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

open LiveCap.Inventory (windows start Pending Shelf renew)
variable {es : List Stamp}

def selected (z : Adaptive) (x : Board s n k es A) (y : First I A G) : Deck s es :=
  chooseDeck z s es ((x 2).addr.symm y.val.2.1).2.1.1
    ((x 1).addr.symm y.val.2.2.1).2.1.1

def future (z : Adaptive) {x : Board s n k (rs ++ ts) A}
    (p : Waiting I x) : Deck s ts :=
  chooseDeck z s ts p.2.1.2.1 p.2.2.1.2.1

theorem renew_selected (z : Adaptive) (x : Board s n (k+1) es A) (y : First I A G) :
    selected z (fun i => renew (x i)) y = selected z x y := rfl

theorem cast_deck {j : ℕ} (eq : k = j) (v : Pending s n j es) :
    ((Equiv.cast (congrArg (fun l => Pending s n l es) eq)).symm v).1 = v.1 := by
  subst j;rfl

theorem start_deck (u : Site n d s jobs V) (hk : LiveCap.Inventory.windows n u.chunk = k+1)
    (i : Fin 3) (v : Fin (u.kept i)) :
    ((start u hk i).addr.symm v).2.1.1 = decks u i v :=
  cast_deck hk.symm ((LiveCap.Inventory.stocked u i).symm v).2

theorem selected_start (z : Adaptive) (u : Site n d s jobs V)
    (hk : LiveCap.Inventory.windows n u.chunk = k+1) (y : First I u.kept F) :
    selected z (start u hk) y = chosen u z y := by
  rw [selected,start_deck,start_deck];rfl

theorem peel_choose (z : Adaptive) (s : ℕ) (rs ts : List Stamp)
    (a b : Deck s (rs++ts)) :
    peel s ts rs (chooseDeck z s (rs++ts) a b) =
      (chooseDeck z s rs (peel s ts rs a).1 (peel s ts rs b).1,
        chooseDeck z s ts (peel s ts rs a).2 (peel s ts rs b).2) := by
  induction rs with
  | nil => rfl
  | cons e es ih =>
    have t := ih a.2 b.2
    have f := congrArg Prod.fst t
    have r := congrArg Prod.snd t
    exact Prod.ext (Prod.ext rfl f) r

namespace Cut
variable (t : Cut u F ls)
    (I : ℕ) (z : Adaptive)
    (x : Board s n k (stamps n ls ++ ts) A)
    (fresh : ∀ i, (x i).w = baseWidths n s)
    (size : ∀ i, (G i).x = 2^(t.base+ls.length))
theorem peel_openWindow (y : First I A G) :
    let o := t.openWindow I z x fresh size y
    peel s ts (stamps n ls) (selected z x y) =
      ((grid (u:=u) (F:=F) ⟨ls,t⟩).symm (box (D u ls) t.ps o.2).1,
        future z (x:=x) o.1) := by
  dsimp only
  rw [selected,peel_choose,word_openWindow,Equiv.symm_apply_apply]
  rfl

theorem peel_closed (p : Passive I x) (b : t.Local) :
    peel s ts (stamps n ls) (selected z x ((t.openWindow I z x fresh size).symm (p,b))) =
      ((grid (u:=u) (F:=F) ⟨ls,t⟩).symm (box (D u ls) t.ps b).1,
        future z (x:=x) p) := by
  rw [t.peel_openWindow I z x fresh size,Equiv.apply_symm_apply]

end Cut

end
end ThinMatmul.LiveChart
