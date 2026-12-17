import MeshJoint
import RamPortPrice
import StraightAlgebraPass

/-! Structural register names and actual gate counts at the interface
between the cleared multiplication layers and the integer projection. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5000
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Emit
open Scale SmoothOrders ShortListScale IntegralPlain BudgetTransfer
open WireNames GroupedRect Layer
open GroupedRect.Combine (blocks blocks_nd Block)
variable {m I x y k r P b v p M : ℕ} {hm : 0<m}

def names (l : Scale.Layers hm I x y k r P b v p)
    (x₀ : Labels M 1 l.X) (y₀ : Labels M 1 l.Y) (z₀ : Labels M 1 l.Z)
    (top : 2≤M) (hi : I≤M) (hx : x≤M) (hy : y≤M)
    (pos : 0<I*(x*y)) : NamedRaw M 1 l.supplied.2.val := by
  have one : 1≤M := by omega
  let g := (Labels.ordinal one).pair (Labels.ordinal one)
  let a := (Labels.ordinal hi).pair ((Labels.ordinal hx).pair (Labels.ordinal hy))
  let t := ((g.pair a).plus (Labels.zero M) top).plus
    (x₀.plus (x₀.plus (Labels.zero M) top) top) top
  have h : 0 < l.supplied.2.val.first.gates.length := by
    let X := Sparse.vector (blocks I x y) blocks_nd l.sx l.nx (eraseSteps l.ax) l.lx
      (fun w => (l.ports w).1)
    let f := fun j : GroupedRect.Combine.Block I x y => Sum.inl (β:=Unit) (((0,0):FiniteFormula.Grid 1 1),j)
    let s := (FiniteFormula.grid 1 1).pair (blocks I x y)
    have nd : s.entries.Nodup := Dense.distinct_pair _ _ FiniteFormula.grid_nd blocks_nd
    change 0 < (Bank.graft (Bank.start _ s nd).N X f).gates.length
    have w : 0 < (blocks I x y).entries.length := by
      change 0 < (blocks I x y).size
      simpa [GroupedRect.Combine.blocks] using pos
    change 0 < X.inputs.entries.length at w
    simp only [Bank.graft,Link.link,List.length_append,List.length_map]
    omega
  refine ⟨t.extend ?_, (y₀.plus (y₀.plus (Labels.zero M) top) top).extend (by decide),
    (z₀.plus (z₀.plus (Labels.zero M) top) top).extend (by decide)⟩
  omega

theorem stream (l : Scale.Layers hm I x y k r P b v p) :
    streamSize l.supplied.2.val ≤ 6*v := by
  let X := Sparse.vector (blocks I x y) blocks_nd l.sx l.nx (eraseSteps l.ax) l.lx
    (fun w => (l.ports w).1)
  let Y := Sparse.vector (blocks I y k) blocks_nd l.sy l.ny (eraseSteps l.ay) l.ly
    (fun w => (l.ports w).2.1)
  let Z := Sparse.vector (blocks I x k) blocks_nd l.sz l.nz (eraseSteps l.az) l.lz
    (fun w => (l.ports w).2.2)
  let f := fun j : GroupedRect.Combine.Block I x y => Sum.inl (β:=Unit) (((0,0):FiniteFormula.Grid 1 1),j)
  let s := (FiniteFormula.grid 1 1).pair (blocks I x y)
  have nd : s.entries.Nodup := Dense.distinct_pair _ _ FiniteFormula.grid_nd blocks_nd
  have c₁ : SourceDebit.compact l.supplied.2.val.first := by
    apply SourceDebit.graft (A:=(Bank.start _ s nd).N) (B:=X) _ _ f
    · exact Nat.le_refl 0
    exact SourceDebit.sparse _ _ _
  have c₂ : SourceDebit.compact l.supplied.2.val.right :=
    show SourceDebit.compact Y from SourceDebit.sparse _ _ _
  have c₃ : SourceDebit.compact l.supplied.2.val.decode :=
    SourceDebit.transposed (N:=Z) (SourceDebit.sparse _ _ _)
  obtain ⟨_,h₁,h₂,h₃⟩ := l.supplied.2.property
  have e : l.supplied.2.val.first.cost ≤ v := h₁
  have g : l.supplied.2.val.right.cost ≤ v := h₂
  have t : l.supplied.2.val.decode.cost ≤ v := h₃
  have a := c₁.bound
  have b := c₂.bound
  have c := c₃.bound
  unfold streamSize
  omega

end ThinMatmul.Aspect.Mesh.Emit
