import StraightAugment
import StraightWalk

namespace ThinMatmul.Aspect.Scale
open IntegralAlgebra IntegralLayers
open IntegralList (ListForm)
open IntegralPlain (Budget Source)
open GroupedCopies (Target)
open GroupedRect.Combine (Batch Block Keys blocks blocks_nd keys keys_nd)
open FiniteFormula (Grid grid grid_nd)
open SmoothOrders (orders)
open Transpose (Network basis)
open ScanCircuit (sumOn)
open scoped Classical
noncomputable section
variable {m I x y k r n d b P : ℕ}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))
open ChainRows
open Layer.Sparse (vectorCost)
open ChainRows.Arrays

theorem from_basis {hm : 0 < m} {S X Y : Type} [DecidableEq S] [DecidableEq Y]
    {xs : List X} {s : Schedule Y} (nd : s.entries.Nodup)
    {h : ℕ} (j : Fin h) {p : Ports h xs S} {q : Ports h s.entries S}
    {f : Y → X → K hm} {fs : StepList hm S P} (h : Acts fs p q f)
    (y : Y) (x : X) (hx : x ∈ xs) :
    Layer.run (raw fs) ((extension hm).h.map ∘ basis (atPort q j y (s.covers _)))
      (atPort p j x hx) = f y x := by
  refine (h.onCopy nd _ j y (s.covers _) ?_ j x hx).trans (by simp)
  intro a z hz
  have eq : atPort q a z hz = atPort q j y (s.covers _) ↔ a = j ∧ z = y := by
    simp [atPort,q.injective.eq_iff]
  simp only [Function.comp_apply,Transpose.basis,Transpose.put,MultiTensor.delta]
  split
  · rename_i w
    rcases eq.mp w with ⟨rfl,rfl⟩
    simp only [(extension hm).h.one,ite_true]
  rw [(extension hm).h.zero]
  grind

def budget (r v b p : ℕ) : Budget where
  products := r
  extra := r
  exponent := p
  allowed a b := a=1 ∧ b=1
  first _ _ := v
  right := v
  decode := v
  leftBits := b
  rightBits := b
  outputBits := b

structure Layers (hm : 0 < m) (I x y k r P b v p : ℕ) where
  X : Type
  Y : Type
  Z : Type
  [dx : DecidableEq X]
  [dy : DecidableEq Y]
  [dz : DecidableEq Z]
  sx : Schedule X
  sy : Schedule Y
  sz : Schedule Z
  nx : sx.entries.Nodup
  ny : sy.entries.Nodup
  nz : sz.entries.Nodup
  ax : StepList hm X P
  ay : StepList hm Y P
  az : StepList hm Z P
  lx : GroupedRect.Combine.Block I x y → X
  ly : GroupedRect.Combine.Block I y k → Y
  lz : GroupedRect.Combine.Block I x k → Z
  ports : Fin r → X × Y × Z
  valid : ∀ i j o, contraction ((List.finRange r).map ports)
    (Layer.run (raw ax) ((extension hm).h.map ∘ basis (lx i)))
    (Layer.run (raw ay) ((extension hm).h.map ∘ basis (ly j)))
    (Layer.run (raw az) ((extension hm).h.map ∘ basis (lz o))) =
      (extension hm).h.map ((tower m).D.embed ((Target I x y k).coeff i j o))
  bx : ∀ f ∈ cleared ax, EdgeBits m b f
  by' : ∀ f ∈ cleared ay, EdgeBits m b f
  bz : ∀ f ∈ cleared az, EdgeBits m b f
  power : IntegralLayers.total ax ay az ≤ p
  wx : I*(x*y)+(I*(x*y)+vectorCost sx P ax.length) ≤ v
  wy : I*(y*k)+vectorCost sy P ay.length ≤ v
  wz : r+vectorCost sz P az.length ≤ v

attribute [instance] Layers.dx Layers.dy Layers.dz

end
end ThinMatmul.Aspect.Scale
