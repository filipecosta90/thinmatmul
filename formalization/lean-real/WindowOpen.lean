import MarkBox
import LiveOpenWindow
set_option maxHeartbeats 1200000
set_option autoImplicit false
namespace ThinMatmul.LiveChart
open PackedBranch
open IntegralAlgebra
open VectorBranch (On Selected)
open ChainRows.Prefix.Machine
open ReaderPolicy WindowPower
open LiveCap (Site)
open PackedHistory (History)
open MultiTensor (delta)


attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d s I m : ℕ} {hm : 0 < m}
    {V : Dots} {jobs : List Job} {F G : Shapes s}
    {q : Plan s jobs F G} {u : Site n d s jobs V}

open Cut
open PackedHistory (Batch Rank Policy execute numbers empty)
open ThinMatmul.Dyadic (Pair level)
open RunClock (Counts State)
open ClockPlan (finish)
open Adaptive (cfg)
open ReaderPolicy.DyadicBlock (itinerary)
open BlockVariance (parts)
open Population (ell)
variable {z : Adaptive} {c : Counts} {a : RunClock.Config} {l : List Batch}
  {ps : List (Piece u F)} {p : Piece u F} {o : Cut.Order u F}
open LiveCap (Stamp steps)
open LiveCap.Inventory (Deck glyph stamps)
open BlockVariance (Tuple Move)
open ReaderResidue (Digits)
variable {es ts : List Stamp} {ls : List ℕ} {e : Stamp}



attribute [local csimp] labels_eq combine_eq
def unzip {A B : Type} (s : ℕ) :
    ((Fin s → A) × (Fin s → B)) ≃ (Fin s → A × B) :=
  ⟨fun v i => (v.1 i,v.2 i), fun f => (fun i => (f i).1,fun i => (f i).2),
    fun _ => rfl,fun _ => rfl⟩

def stamped (s : ℕ) : (es : List Stamp) → Deck s es ≃ (Fin s → Tuple (es.map glyph))
  | [] => ⟨fun _ _ => (),fun _ => (),fun _ => rfl,fun _ => rfl⟩
  | e::es =>
    ((Equiv.refl (Fin s → (glyph e).Slot)).prodCongr (stamped s es)).trans (unzip s)

theorem pack_eq : @pack = @stamped := by
  funext s es
  induction es with
  | nil => rfl
  | cons e es ih =>
    apply Equiv.ext; intro v; funext i
    exact Prod.ext rfl (congrFun (congrArg (fun f => f v.2) ih) i)
attribute [local csimp] pack_eq

def serialRows (D : Digits n m) : (ps : List (ReaderResidue.Shape n)) →
    (Fin ps.length → Tuple D.moves) ≃ Tuple (bundle D ps)
  | [] => ⟨fun _ => (),fun _ i => Fin.elim0 i,fun _ => funext fun i => Fin.elim0 i,fun _ => rfl⟩
  | _::ps =>
    let g : (Fin (ps.length+1) → Tuple D.moves) ≃
        Tuple D.moves × (Fin ps.length → Tuple D.moves) :=
      ⟨fun f => (f 0,fun i => f i.succ),fun x => Fin.cases x.1 x.2,
        fun f => funext fun i => by cases i using Fin.cases <;> simp,fun x => by simp⟩
    (g.trans ((Equiv.refl _).prodCongr (serialRows D ps))).trans (combine ..)


theorem rowsOf_eq : @rowsOf = @serialRows := by
  funext n m D ps
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [rowsOf,serialRows,ih]
attribute [local csimp] rowsOf_eq

def splitDeck (s : ℕ) (ts : List Stamp) : (es : List Stamp) →
    Deck s (es ++ ts) ≃ Deck s es × Deck s ts
  | [] => ⟨fun x => ((),x),Prod.snd,fun _ => rfl,fun _ => rfl⟩
  | e::es => ((Equiv.refl (Fin s → (glyph e).Slot)).prodCongr
      (splitDeck s ts es)).trans (Equiv.prodAssoc _ _ _).symm


theorem peel_eq : @peel = @splitDeck := by
  funext s ts es
  induction es with
  | nil => rfl
  | cons e es ih => rw [peel,splitDeck,ih]
attribute [local csimp] peel_eq

def serialized (p : Piece u F) : Deck s (stamps n p.1) ≃ p.2.SmallWord :=
  (pack s _).trans ((Equiv.arrowCongr (finCongr p.2.length.symm)
    (castOrder (ordered_digits u p.1)).e).trans (rowsOf (D u p.1) p.2.ps))


theorem grid_eq : @grid = @serialized := rfl
end ThinMatmul.LiveChart

namespace ThinMatmul.LiveCap.Inventory
open ThinMatmul.Dyadic (Pair)
open PackedBranch (Job Shapes Dots)
open LiveChart (First chooseDeck weave peel)
open MultiState (Shape scheduled)

variable {n s k I v : ℕ} {V : Dots} {F : Shapes s}
  {es rs ts : List Stamp} {z : Adaptive}

attribute [local csimp] LiveChart.peel_eq
def shellNow (x : Shelf s n k (rs ++ ts) v) :
    Fin v ≃ Spare x × Deck s rs × Fields x.w :=
  x.addr.symm.trans
    { toFun a :=
        let p := peel s ts rs a.2.1.1
        ((a.1,p.2,a.2.1.2),p.1,a.2.2)
      invFun a := (a.1.1,((peel s ts rs).symm (a.2.1,a.1.2.1),a.1.2.2),a.2.2)
      left_inv _ := by simp
      right_inv _ := by simp }


theorem shell_eq : @shell = @shellNow := rfl
attribute [local csimp] shell_eq

def exposeNow (I : ℕ) (F : Shapes s) (z : Adaptive) (x : Board s n k (rs ++ ts) V) :
    First I V F ≃ Waiting I x × Current x F :=
  ((rawRows I V F).trans ((Equiv.refl _).prodCongr
    ((shell (x 2)).prodCongr ((shell (x 1)).prodCongr (Equiv.refl _))))).trans
  { toFun p :=
      let a := p.2.1
      let b := p.2.2.1
      let g := weave z s rs (a.2.1,b.2.1)
      ((p.1,a.1,b.1,g.2),g.1,b.2.2,a.2.2,p.2.2.2)
    invFun p :=
      let g := (weave z s rs).symm (p.2.1,p.1.2.2.2)
      (p.1.1,(p.1.2.1,g.1,p.2.2.2.1),(p.1.2.2.1,g.2,p.2.2.1),p.2.2.2.2)
    left_inv _ := by simp
    right_inv _ := by simp }


theorem expose_eq : @expose = @exposeNow := rfl
attribute [local csimp] expose_eq

end ThinMatmul.LiveCap.Inventory

namespace ThinMatmul.LiveChart
open ThinMatmul.Dyadic (Pair)
open PackedBranch (Job Shapes Dots)
open ReaderPolicy.Residues (Physical)
open ReaderResidue (Digits Shape)
open BlockVariance (Tuple)
open LiveCap (Stamp Site)
open LiveCap.Inventory (Board Waiting Deck Fields baseWidths Current expose stamps shell)

variable {n d s k I m U L : ℕ} {V A : Dots} {F G : Shapes s}
    {jobs : List Job} {u : Site n d s jobs V} {ls : List ℕ}
    {rs ts : List Stamp} {z : Adaptive} {ps : List (Shape n)}



attribute [local csimp] labels_eq combine_eq
def physicalRows (D : Digits n m) :
    (ps : List (Shape n)) → ShapeBounds ps U L →
      (Fin ps.length → WindowCell D U L) ≃ Physical D.Labels ps
  | [], _ => ⟨fun _ => (),fun _ i => Fin.elim0 i,
      fun _ => funext fun i => Fin.elim0 i,fun _ => rfl⟩
  | p::ps, h =>
    let e := h p List.mem_cons_self
    let first := (labels D).symm.prodCongr
       ((finCongr e.1.symm).prodCongr
         ((finCongr e.2.1.symm).prodCongr (finCongr e.2.2.symm)))
    (peelIndex _ ps.length).trans
      (first.prodCongr (physicalRows D ps (fun i hi => h i (List.mem_cons_of_mem _ hi))))


theorem shapeRows_eq : @shapeRows = @physicalRows := by
  funext n m U L D ps h
  induction ps with
  | nil => rfl
  | cons p ps ih => erw [shapeRows,physicalRows,ih]
attribute [local csimp] shapeRows_eq

namespace Cut
variable (t : Cut u F ls)
    (I : ℕ) (z : Adaptive)
    (x : Board s n k (stamps n ls ++ ts) A)
    (fresh : ∀ i, (x i).w = baseWidths n s)
    (size : ∀ i, (G i).x = 2^(t.base+ls.length))

attribute [local csimp] pack_eq
def cellColumns :
    Current x G ≃ (Fin t.ps.length → WindowCell (D u ls) (n^92) (2^(t.base+ls.length))) :=
  let toDigit := (pack s _).trans
    (Equiv.arrowCongr (Equiv.refl _) (castOrder (ordered_digits u ls)).e)
  let toAxis := fun i => Equiv.piCongrRight (fun j => finCongr (congrFun (fresh i) j))
  let toMonomial := Equiv.piCongrRight (fun j => finCongr (size j))
  (toDigit.prodCongr ((toAxis 1).prodCongr
      ((toAxis 2).prodCongr toMonomial))).trans
    ((zipColumns (B:=Tuple (D u ls).moves) (C:=Fin (n^92)) (E:=Fin (n^92)) (H:=Fin (2^(t.base+ls.length))) s).trans (Equiv.arrowCongr (finCongr t.length.symm) (Equiv.refl _)))


theorem columns_eq : @columns = @cellColumns := rfl
attribute [local csimp] columns_eq



def placeHere :
    Current x G ≃ t.Local :=
  (t.columns x fresh size).trans (shapeRows _ _ t.row_sizes)


theorem placeWindow_eq : @placeWindow = @placeHere := rfl
attribute [local csimp] placeWindow_eq
attribute [local csimp] LiveCap.Inventory.expose_eq
def exposeHere :
    First I A G ≃ Passive I x × t.Local :=
  (expose I G z x).trans ((Equiv.refl _).prodCongr (t.placeWindow x fresh size))


theorem openWindow_eq : @openWindow = @exposeHere := rfl
end Cut
end ThinMatmul.LiveChart