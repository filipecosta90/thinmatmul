import RamPortBasis
namespace ThinMatmul.WordRAM.Flat.Registers
open Transpose GroupedRect BatchBuilder
open BatchBuilder.Cells
variable {I O J T R : Type} {t a w : ℕ}

namespace Alloc

def mix [DecidableEq R] (ha : 0<a) {B : Cells I R a} (p : Alloc B.N w)
    (r : R) (y : Fin a → B.O) (c : Fin a → ℤ) :
    Alloc (B.combine r y c).N w :=
  fresh p (mixer c) ((Label.tag (.ord a) (.ord a)).tag (.tag (.ord a) .unit))
    (Sum.elim (B.row r) y) (by
      change (((Label.ord a).tag (.ord a)).tag (.tag (.ord a) .unit)).fee + 8 ≤
        512*(BatchBuilder.inputs a).size
      rw [BatchBuilder.inputs,Schedule.size_either,Schedule.size_fin]
      simp only [Label.tag_fee,Label.ord_fee,Label.unit_fee]
      omega)

variable {A : Type} [Lean.Grind.CommRing A] (D : Copies.Coordinates ℤ A a)

def multRow [DecidableEq R] {B : Cells I R a} (p : Alloc B.N w) (r : R) (c : A) :
    Alloc (B.record r (mult D c) (B.row r)).N w :=
  fresh p (mult D c) ((Label.ord a).tag (.tag (.ord a) .unit)) (B.row r) (by
    change ((Label.ord a).tag (.tag (.ord a) .unit)).fee + 8 ≤ 512*(Schedule.fin a).size
    simp only [Schedule.size_fin,Label.tag_fee,Label.ord_fee,Label.unit_fee]
    have := D.pos
    omega)

def store [DecidableEq R] (B : Cells I R a) (p : Alloc B.N w) :
    (g : Gate A R) → Alloc (Cells.write D B g).N w
  | .clear _ => ⟨p.name,p.bound⟩
  | .add r s => mix D.pos p r (B.row s) (fun _ => 1)
  | .sub r s => mix D.pos p r (B.row s) (fun _ => -1)
  | .scale c r => multRow D p r c

def writing [DecidableEq R] : (gs : List (Gate A R)) → (B : Cells I R a) → Alloc B.N w →
    Alloc (gs.foldl (Cells.write D) B).N w
  | [],_,p => p
  | g::gs,B,p => writing gs (Cells.write D B g) (store D B p g)

def loading [DecidableEq R] (f : I → R) : (xs : List I) → (B : Cells I R a) → Alloc B.N w →
    Alloc (xs.foldl (inject D f) B).N w
  | [],_,p => p
  | i::l,B,p => loading f l (inject D f B i) (mix D.pos p (f i) (fun _ => B.source i)
      (fun j => D.coord j 1))

def lifted [DecidableEq I] (P : Network A I O) (x : Label I) :
    Alloc (lift D P).N (x.fee+32) :=
  letI := P.eqReg
  writing D P.gates _
    (loading D P.input P.inputs.entries (init P.inputs P.inDistinct)
      (initial _ _ x))

def draw (ha : 0 < a) (W : Fin t → Fin a → ℤ) (i : Fin t) {P : Network ℤ I O}
    (p : Alloc P w) (f : Fin a → O) :
    Alloc (Bank.graft P (linear W i) f) w :=
  fresh p (linear W i) ((Label.ord a).tag (.tag .unit .unit)) f (by
    change ((Label.ord a).tag (.tag .unit .unit)).fee + 8 ≤ 512*(Schedule.fin a).size
    simp only [Schedule.size_fin,Label.tag_fee,Label.ord_fee,Label.unit_fee]
    omega)

def stacked (ha : 0 < a) (W : Fin t → Fin a → ℤ) :
    (l : List (Fin t)) → {O : Type} → (P : Network ℤ I O) →
      (f : Fin t → Fin a → O) → (out : Fin t → O) → Alloc P w →
      Alloc (stack W l P f out) w
  | [],_,_,_,out,p => ports p (Schedule.fin t) (List.nodup_finRange _) out
  | i::l,_,P,f,out,p =>
    stacked ha W l (Bank.graft P (linear W i) (f i)) (fun j => Sum.inl ∘ f j)
      (fun j => if j = i then .inr () else .inl (out j)) (draw ha W i p (f i))

end Alloc
end ThinMatmul.WordRAM.Flat.Registers
