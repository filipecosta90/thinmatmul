import TiltDirectWrite

/-! Produce the three integer-vector lists and the documentable
non-scalar charge. The scale entries need no evaluation in E. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6300
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat.Direct
open Lean.Grind Transpose GroupedRect
open BoundedBank (Allowed)
open IntegralAlgebra SmoothOrders
variable {m s P : ℕ}

def scan (fs : Code m s P) (vs : List (Coeff m)) :=
  (fs.length*(s+1)+vs.length+1)*20

structure Bundle (m : ℕ) where
  first : List (Coeff m)
  right : List (Coeff m)
  decode : List (Coeff m)
  traversal : ℕ

namespace Bundle

variable (z : Bundle m)

def size := z.first.length + z.right.length + z.decode.length

def issue (hm : 0 < m) :=
  (programs hm z.first,programs hm z.right,programs hm z.decode)

def arithmetic (n : ℕ) :=
  matrixBill (m:=m) n z.first + matrixBill (m:=m) n z.right + matrixBill (m:=m) n z.decode

/-- A sequential table lookup scans at most the dimension of the algebra.
Allow four such lookups per multiply-add, including the output position.
Each list node and each written index is covered by a quadratic word fee. -/
def index (m : ℕ) := 128*(m+2)^6

def extra (hm : 0 < m) :=
  z.traversal + 3*(Digits.setup m hm).out.2 + (z.size+1)*index m

end Bundle
end ThinMatmul.BudgetTransfer.Flat.Direct

namespace ThinMatmul.BudgetTransfer.Flat.Data
open ShortListScale IntegralPlain SmoothOrders IntegralAlgebra
open Direct (Bundle scan row)
variable {I x y k m n q t d C M u v : ℕ} (a : Data I x y k m)

def vectors (t u v : ℕ) : Bundle m :=
  let l := Direct.layers (m:=m) a.first
  let r := Direct.layers (m:=m) a.right
  let o := Direct.layers (m:=m) a.output
  let f := Direct.write (I*(x*y)) a.s l t
  let g := Direct.write (I*(y*k)) a.r r t
  let h := Direct.write a.r (I*(x*k)) o.reverse t
  ⟨Direct.copies (u*v) f.1,g.1,h.1,
   ((scan (m:=m) a.first l + scan (m:=m) a.right r + scan (m:=m) a.output o) +
     (o.length+1)*8) + (f.2 + g.2 + h.2) + Direct.copyCharge (u*v) f.1 +
     16*(I+x+y+k+u+v+4)^2⟩

variable (hn : 513 ≤ n) (hm : M^2 ≤ n) (pos : 1 ≤ M)
  (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k) (h : a.WideValid n d C M)
  (room : q ≤ u*v)

theorem vectors_exact :
    let G := ((a.wideSourceCode hn hm pos p s h).2 u v room).1
    let mult := BatchBuilder.Cells.mult (tower m).D
    (a.vectors t u v).issue h.hm =
      ((Direct.scalars G.first.gates).map mult,(Direct.scalars G.right.gates).map mult,
       (Direct.scalars G.decode.gates).map mult) ∧
    (a.vectors t u v).arithmetic n = Scales.stream n G := by
  obtain ⟨l,r,o⟩ := a.direct_tables hn hm pos p s h room
  simp only [vectors,Bundle.issue,Bundle.arithmetic,Direct.write_eq]
  exact ⟨congrArg₂ Prod.mk (Direct.programs_eq h.hm l) (congrArg₂ Prod.mk
      (Direct.programs_eq h.hm r) (Direct.programs_eq h.hm o)),
    congrArg₂ Nat.add (congrArg₂ Nat.add (Direct.charge_eq n l) (Direct.charge_eq n r))
      (Direct.charge_eq n o)⟩

theorem vectors_size :
    (a.vectors t u v).size ≤ BudgetTransfer.emittedSize (a.wideSourceCode hn hm pos p s h) room := by
  let G := ((a.wideSourceCode hn hm pos p s h).2 u v room).1
  obtain ⟨l,r,o⟩ := a.direct_tables hn hm pos p s h room
  have gl := Direct.scalar_count G.first.gates
  have gr := Direct.scalar_count G.right.gates
  have go := Direct.scalar_count G.decode.gates
  rw [l,List.length_map] at gl
  rw [r,List.length_map] at gr
  rw [o,List.length_map] at go
  simp only [vectors,Bundle.size,Direct.write_eq]
  exact Nat.add_le_add (Nat.add_le_add
    (gl.trans (Nat.le_add_left ..)) (gr.trans (Nat.le_add_left ..))) (go.trans (Nat.le_add_left ..))

end ThinMatmul.BudgetTransfer.Flat.Data
