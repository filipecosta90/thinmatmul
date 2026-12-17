import RamPortPass
import TraceBudget

/-! The entire register contribution is polynomial in three inputs:
the number of pieces, the preprojection bound and the final archive
and network bound. -/
namespace ThinMatmul.BudgetTransfer
open WordRAM.Flat.Registers
open Cascade.Compile (Poly)
open ShortListScale SmoothOrders SingleRun IntegralPlain
open GroupedRect.Combine GroupedCopies IntegralList
variable {n I x y k u v r e z b m : ℕ}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def postPrice (m b z : ℕ) :=
  3*(3*(8+m*(Wiring.stagePrice b+300)+32)*(z+1)+
    264*((3*m+1)*base z z z z z z+32+512*z+1)*(z+1)^2)

theorem stage_poly {f : ℕ → ℕ} (h : Poly f) : Poly (fun i => Wiring.stagePrice (f i)) := by
  have h₃ := h.mul (h.mul h)
  have bit : Poly (fun i => Wiring.digitPrice (f i)) :=
    (((Poly.constant 80).mul (h.add (Poly.constant 1))).mul (h.add (Poly.constant 10))).add
      (Poly.constant 4)
  have p : Poly (fun i => Wiring.prefixPrice (f i)) :=
    (Poly.constant 4).add ((h.add h₃).mul (bit.add (Poly.constant 32)))
  exact (p.add (h₃.mul (((Poly.constant 52).mul h₃).add (Poly.constant 128)))).add
    (Poly.constant 16)

theorem postPrice_poly {f g h : ℕ → ℕ} (p : Poly f) (q : Poly g) (u : Poly h) :
    Poly (fun i => postPrice (f i) (g i) (h i)) := by
  have e := Poly.constant 1
  have l := u.add e
  have scale : Poly (fun i => base (h i) (h i) (h i) (h i) (h i) (h i)) :=
    (Poly.constant 1024).mul ((((((u.add u).add u).add u).add u).add u).add e)
  have t := ((Poly.constant 8).add (p.mul ((stage_poly q).add (Poly.constant 300)))).add
    (Poly.constant 32)
  have w := (((((Poly.constant 3).mul p).add e).mul scale).add (Poly.constant 32)).add
    ((Poly.constant 512).mul u)
  exact (Poly.constant 3).mul ((((Poly.constant 3).mul t).mul l).add
    (((Poly.constant 264).mul (w.add e)).mul (l.power 2)))

theorem postPrice_bound {F : ListForm ℤ (Target I x y k) r e} {P : Batch F u v}
    (p : Wiring P (wiringCost n b)) (l : Three P (registerWidth n I x y k u v))
    (first : P.first.cost ≤ z) (right : P.right.cost ≤ z) (decode : P.decode.cost ≤ z)
    (sz : (WordRAM.Flat.frame F P).size ≤ z) (count : (indices n).length ≤ m) :
    p.frameOf l = WordRAM.Flat.frame F P ∧ p.visits l ≤ postPrice m b z := by
  obtain ⟨eq,h⟩ := p.deliver l first right decode sz
  have a : base I x y k u v ≤ base z z z z z z := by
    rw [WordRAM.Flat.Frame.size] at sz
    unfold base
    omega
  refine ⟨eq,h.trans ?_⟩
  unfold postPrice registerWidth wiringCost
  gcongr

end ThinMatmul.BudgetTransfer
