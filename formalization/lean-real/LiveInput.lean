import Adaptive
import LivePosition

/-! The incoming equivalence uses the two actual funded dot
registers. Read one digit per root and stamp from its public axis.
The complementary digits and the shared indices are passive. -/
namespace ThinMatmul.LiveChart
open PackedBranch
open IntegralAlgebra
open VectorBranch (On Selected)
open ChainRows.Prefix.Machine
open ReaderPolicy WindowPower
open LiveCap (Site)
open PackedHistory (History)
open MultiTensor (delta)
open scoped Classical
noncomputable section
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

open LiveCap.Inventory (stocked Extra windows Pending Fields)
open MultiState (scheduled Shape)
abbrev Auxiliary (u : Site n d s jobs V) :=
  LiveCap.Inventory.Shared n s (LiveCap.Inventory.windows n u.chunk)
abbrev Stock (u : Site n d s jobs V) := Deck s (stamps n u.chunk)
abbrev Bare (u : Site n d s jobs V) (I : ℕ) (F : Shapes s) :=
  Fin I × Fin (u.kept 2) × Fin (u.kept 1) × Fields (Shape.x ∘ F)

def bare (u : Site n d s jobs V) (I : ℕ) (F : Shapes s) :
    First I u.kept F ≃ Bare u I F where
  toFun x := (x.val.1,x.val.2.1,x.val.2.2.1,fun i => ⟨x.val.2.2.2 i,scheduled.mp x.property i⟩)
  invFun x := ⟨(x.1,x.2.1,x.2.2.1,fun i => (x.2.2.2 i).val),
    scheduled.mpr fun i => (x.2.2.2 i).isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

def decks (u : Site n d s jobs V) (i : Fin 3) (x : Fin (u.kept i)) : Stock u :=
  ((stocked u i).symm x).2.1

def takeTwo (u : Site n d s jobs V) (i : Fin 3) :
    Fin (u.kept i) ≃ Stock u × (Extra u i × Auxiliary u) :=
  (stocked u i).symm.trans
    ⟨fun x => (x.2.1,x.1,x.2.2),fun x => (x.2.1,x.1,x.2.2),fun _ => rfl,fun _ => rfl⟩

def rejoin {A B C : Type} : A × B × C ≃ B × A × C where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def opening (u : Site n d s jobs V) (z : Adaptive) :
    Fin (u.kept 2) × Fin (u.kept 1) ≃
      Stock u × (Extra u 2 × Auxiliary u) × Fin (u.kept 1) :=
  ((takeTwo u 2).prodCongr (takeTwo u 1)).trans
    ((Equiv.prodProdProdComm ..).trans (((weave z s _).prodCongr (Equiv.refl _)).trans
      ((Equiv.prodAssoc ..).trans
        ((Equiv.refl _).prodCongr (rejoin.trans
          ((Equiv.refl _).prodCongr (takeTwo u 1).symm))))))

theorem opened (u : Site n d s jobs V) (z : Adaptive) (a : Fin (u.kept 2)) (b : Fin (u.kept 1)) :
    (opening u z (a,b)).1 =
      chooseDeck z s (stamps n u.chunk) (decks u 2 a) (decks u 1 b) := rfl

def reserve (u : Site n d s jobs V) :
    Extra u 2 × Auxiliary u ≃ Fin (V 2/u.space * LiveCap.shared s n u.chunk) := by
  have h : Fintype.card (Extra u 2 × Auxiliary u) =
      V 2/u.space * LiveCap.shared s n u.chunk := by
    unfold Extra Auxiliary
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
      LiveCap.Inventory.shared_count,LiveCap.shared,
      show 2*s*(parts (ell n) u.chunk).length =
        s*LiveCap.Inventory.windows n u.chunk+s*LiveCap.Inventory.windows n u.chunk by unfold LiveCap.Inventory.windows; ring,pow_add,Nat.mul_assoc]
  exact ((LiveCap.Inventory.Numeral.spare u 2).prod
    (LiveCap.Inventory.Numeral.banks n s (LiveCap.Inventory.windows n u.chunk))).reindex (by
      rw [LiveCap.Inventory.Numeral.card]; exact h)

def openingRows (u : Site n d s jobs V) (I : ℕ) (F : Shapes s) (z : Adaptive) :
    Bare u I F ≃ Stock u × Fin (u.passive I F) :=
  let e := opening u z
  let a : Bare u I F ≃ (Fin (u.kept 2) × Fin (u.kept 1)) ×
      (Fin I × Fields (Shape.x ∘ F)) :=
    ⟨fun x => ((x.2.1,x.2.2.1),x.1,x.2.2.2),
      fun x => (x.2.1,x.1.1,x.1.2,x.2.2),fun _ => rfl,fun _ => rfl⟩
  let b : ((Extra u 2 × Auxiliary u) × Fin (u.kept 1)) × (Fin I × Fields (Shape.x ∘ F)) ≃
      ((Fin I × (Extra u 2 × Auxiliary u)) × Fin (u.kept 1)) × Fields (Shape.x ∘ F) :=
    ⟨fun x => (((x.2.1,x.1.1),x.1.2),x.2.2),
      fun x => ((x.1.1.2,x.1.2),x.1.1.1,x.2),fun _ => rfl,fun _ => rfl⟩
  let g := LiveCap.Inventory.pair (LiveCap.Inventory.pair (LiveCap.Inventory.pair
    (Equiv.refl (Fin I)) (reserve u)) (Equiv.refl (Fin (u.kept 1))))
    (LiveCap.Inventory.tuple s (w:=Shape.x ∘ F) (Z:=fun i => Fin ((F i).x))
       (fun _ => Equiv.refl _))
  (a.trans (e.prodCongr (Equiv.refl _))).trans
    ((Equiv.prodAssoc ..).trans ((Equiv.refl _).prodCongr (b.trans g)))

def layout (o : Cut.Order u F) (I : ℕ) (z : Adaptive) : Layout u I F :=
  (((bare u I F).trans (openingRows u I F z)).trans
    ((ribbon o).prodCongr (Equiv.refl _))).symm

def chosen (u : Site n d s jobs V) (z : Adaptive) (x : First I u.kept F) : Stock u :=
  chooseDeck z s (stamps n u.chunk) (decks u 2 x.val.2.1) (decks u 1 x.val.2.2.1)

theorem initial (o : Cut.Order u F) (z : Adaptive) (x : First I u.kept F) :
    ((layout o I z).symm x).1 = ribbon o (chosen u z x) := rfl

end
end ThinMatmul.LiveChart
