import Adaptive
import LiveBoard
import LiveInput

/-! Open both incoming registers at one window. Leave the untouched
complement, the passive indices and the subsequent windows unchanged. -/
namespace ThinMatmul.LiveCap.Inventory
open ThinMatmul.Dyadic (Pair)
open PackedBranch (Job Shapes Dots)
open LiveChart (First chooseDeck weave peel)
open MultiState (Shape scheduled)
noncomputable section
variable {n s k I v : ℕ} {V : Dots} {F : Shapes s}
  {es rs ts : List Stamp} {z : Adaptive}

abbrev Spare (x : Shelf s n k (rs ++ ts) v) :=
  x.P × Pending s n k ts

def shell (x : Shelf s n k (rs ++ ts) v) :
    Fin v ≃ Spare x × Deck s rs × Fields x.w :=
  x.addr.symm.trans
    { toFun a :=
        let p := peel s ts rs a.2.1.1
        ((a.1,p.2,a.2.1.2),p.1,a.2.2)
      invFun a := (a.1.1,((peel s ts rs).symm (a.2.1,a.1.2.1),a.1.2.2),a.2.2)
      left_inv _ := by simp
      right_inv _ := by simp }

theorem shell_deck (x : Shelf s n k (rs ++ ts) v) (a : Fin v) :
    (shell x a).2.1 = (peel s ts rs (x.addr.symm a).2.1.1).1 := rfl

abbrev Waiting (I : ℕ) (x : Board s n k (rs ++ ts) V) :=
  Fin I × Spare (x 2) × Spare (x 1) × Deck s rs

abbrev Current (x : Board s n k (rs ++ ts) V) (F : Shapes s) :=
  Deck s rs × Fields (x 1).w × Fields (x 2).w × Fields (Shape.x ∘ F)

def rawRows (I : ℕ) (V : Dots) (F : Shapes s) :
    First I V F ≃ Fin I × Fin (V 2) × Fin (V 1) × Fields (Shape.x ∘ F) where
  toFun x := (x.val.1,x.val.2.1,x.val.2.2.1,fun i => ⟨x.val.2.2.2 i,scheduled.mp x.property i⟩)
  invFun x := ⟨(x.1,x.2.1,x.2.2.1,fun i => (x.2.2.2 i).val),
    scheduled.mpr fun i => (x.2.2.2 i).isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

def expose (I : ℕ) (F : Shapes s) (z : Adaptive) (x : Board s n k (rs ++ ts) V) :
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

theorem expose_active (z : Adaptive) (x : Board s n k (rs ++ ts) V) (y : First I V F) :
    (expose I F z x y).2.1 =
      chooseDeck z s rs (shell (x 2) y.val.2.1).2.1 (shell (x 1) y.val.2.2.1).2.1 := rfl

theorem expose_passive (z : Adaptive) (x : Board s n k (rs ++ ts) V) (y : First I V F) :
    let a := shell (x 2) y.val.2.1
    let b := shell (x 1) y.val.2.2.1
    (expose I F z x y).1 = (y.val.1,a.1,b.1,chooseDeck z s rs b.2.1 a.2.1) := rfl

end
end ThinMatmul.LiveCap.Inventory
