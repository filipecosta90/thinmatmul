import RamPortWiring

/-! Wire data consumed by first-occurrence numbering. The inputs are
the preprojection coefficient and port tables and the list of first
keys. Integer component networks and their register tags are computed
by the metered wiring and structural allocation recursions. The fee
counts the assembly of register operands, selection, numbering and
schema descriptions. Arithmetic of coefficients and logical indices
and evaluation of the original tables are separate. -/
namespace ThinMatmul.WordRAM.Flat.Registers
open Transpose GroupedRect GroupedRect.Combine GroupedCopies IntegralList
variable {I O A : Type} {a w z d x y k r e u v t f b n : ℕ}

namespace Wired
variable {P : Network ℤ I O}

def ready (p : Wired P t) : Network ℤ I O :=
  {P with input := fun i => (p.src i).1, output := fun i => (p.dst i).1, gates := p.data.list}

theorem ready_eq (p : Wired P t) : p.ready = P := by
  simp only [ready,funext p.src_ok,funext p.dst_ok,p.data.exact]

def number (p : Wired P t) (l : Alloc P w) := Freeze.numbered p.ready l.name.port

theorem number_eq (p : Wired P t) (l : Alloc P w) :
    (p.number l).1 = freeze P :=
  (Freeze.numbered_eq p.ready l.name.port).trans (congrArg freeze p.ready_eq)

def visits (p : Wired P t) (l : Alloc P w) :=
  p.data.cost + 2*t*(P.inputs.size+P.outputs.size)+16*l.name.symbols+(p.number l).2

theorem bound (p : Wired P t) (l : Alloc P w) (work : P.cost ≤ n) (len : (freeze P).size ≤ n) :
    p.visits l ≤ 3*t*(n+1)+264*(w+512*n+1)*(n+1)^2 := by
  have a := l.fee work
  have h := l.name.symbols_le
  have b := Freeze.numbered_bound p.ready l.name.port
    (show (freeze p.ready).size ≤ n by rw [ready_eq];exact len)
  have cost : (p.number l).2 ≤ 256*(w+512*n+1)*(n+1)^2 :=
    b.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 256 (Nat.succ_le_succ a)))
  have c : 16*l.name.symbols ≤ 8*(w+512*n+1)*(n+1)^2 :=
    (show 16*l.name.symbols ≤ 8*(w+512*n+1) by omega).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  rw [frozen_size] at len
  have x := p.data.bound.trans (Nat.mul_le_mul_left t (by omega : P.gates.length+1 ≤ n+1))
  have y := Nat.mul_le_mul_left (2*t) (by omega : P.inputs.size+P.outputs.size ≤ n+1)
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add x y) c) cost).trans
  exact le_of_eq (by ring)

end Wired

local instance : DecidableEq (Target d x y k).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

namespace Wiring
variable {F : ListForm ℤ (Target d x y k) r e} {P : Batch F u v}

def frameOf (p : Wiring P t) (l : Three P w) : Frame d x y k r e u v :=
  ⟨List.ofFn F.choose,List.length_ofFn,(p.first.number l.first).1,
    (p.right.number l.right).1,(p.decode.number l.decode).1⟩

def visits (p : Wiring P t) (l : Three P w) :=
  p.first.visits l.first+p.right.visits l.right+p.decode.visits l.decode

theorem deliver (p : Wiring P t) (l : Three P w) (first : P.first.cost ≤ n)
    (right : P.right.cost ≤ n) (decode : P.decode.cost ≤ n) (sz : (frame F P).size ≤ n) :
    p.frameOf l = frame F P ∧
    p.visits l ≤ 3*(3*t*(n+1)+264*(w+512*n+1)*(n+1)^2) := by
  constructor
  · simp only [frameOf,frame,Wired.number_eq]
  simp only [frame,Frame.size] at sz
  apply (Nat.add_le_add (Nat.add_le_add (p.first.bound l.first first (by omega))
      (p.right.bound l.right right (by omega))) (p.decode.bound l.decode decode (by omega))).trans
  exact le_of_eq (by ring)

end Wiring
end ThinMatmul.WordRAM.Flat.Registers
