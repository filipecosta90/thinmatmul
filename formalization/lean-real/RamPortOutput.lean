import RamPortBatch
import RamWireFreezeNames

/-! Meter ordinary and exceptional rows after lowering. The raw data
here are the input and output port values, the gate lists and the key
list. The count covers the bit representation of the label schema,
the bit cost of reading/comparing each register operand, and the whole
walk over these lists. Construction of the underlying table values is
separate. -/
namespace ThinMatmul.WordRAM.Flat.Registers
open Transpose GroupedRect GroupedRect.Combine GroupedCopies IntegralList
variable {I O : Type} {w n d x y k r e u v : ℕ}

theorem charge_le (P : Network ℤ I O) : charge P ≤ P.cost := Nat.le_add_left ..

namespace Alloc
variable {P : Network ℤ I O}

def stream (p : Alloc P w) := Freeze.numbered P p.name.port

def time (p : Alloc P w) := 16*p.name.symbols+p.stream.2

theorem exact (p : Alloc P w) : p.stream.1 = freeze P :=
  Freeze.numbered_eq P p.name.port

theorem fee (p : Alloc P w) (cost : P.cost ≤ n) :
    p.name.fee ≤ w + 512*n :=
  p.bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 512 ((charge_le P).trans cost)) _)

theorem price (p : Alloc P w) (cost : P.cost ≤ n) (le : (freeze P).size ≤ n) :
    p.time ≤ 264*(w+512*n+1)*(n+1)^2 := by
  have a := p.fee cost
  have h := p.name.symbols_le
  have b := Freeze.numbered_bound P p.name.port le
  have d : p.stream.2 ≤ 256*(w+512*n+1)*(n+1)^2 :=
    b.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 256 (Nat.succ_le_succ a)))
  have c : 16*p.name.symbols ≤ 8*(w+512*n+1)*(n+1)^2 :=
    (show 16*p.name.symbols ≤ 8*(w+512*n+1) by omega).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  exact (Nat.add_le_add c d).trans_eq (by ring)
end Alloc

local instance : DecidableEq (Target d x y k).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

namespace Three
variable {F : ListForm ℤ (Target d x y k) r e} {B : Batch F u v}

def read (s : Three B w) : Frame d x y k r e u v :=
  ⟨List.ofFn F.choose,List.length_ofFn,s.first.stream.1,s.right.stream.1,s.decode.stream.1⟩

def fee (s : Three B w) := s.first.time+s.right.time+s.decode.time

theorem read_eq (s : Three B w) : s.read = frame F B := by
  simp only [read,frame,Alloc.exact]

theorem bound (s : Three B w) (l : B.first.cost ≤ n) (j : B.right.cost ≤ n)
    (o : B.decode.cost ≤ n) (sz : (frame F B).size ≤ n) :
    s.fee ≤ 792*(w+512*n+1)*(n+1)^2 := by
  simp only [frame,Frame.size] at sz
  apply (Nat.add_le_add (Nat.add_le_add (s.first.price l (by omega))
      (s.right.price j (by omega))) (s.decode.price o (by omega))).trans
  exact le_of_eq (by ring)

end Three
end ThinMatmul.WordRAM.Flat.Registers

namespace ThinMatmul.BudgetTransfer
open ShortListScale SmoothOrders SingleRun IntegralPlain
open WordRAM.Flat.Registers
variable {n q C d t L I x y k u v e r : ℕ} {ρ : ℝ}

local instance : DecidableEq (GroupedCopies.Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def registerWidth (n I x y k u v : ℕ) :=
  (3*(indices n).length+1)*base I x y k u v+32

def register_pass (m : choices n → ℕ)
    (sources : ∀ j, Emitted (limits n q I x y (overhead C)) I x y k (m j) q)
    (size : ∀ j, 0 < m j ∧ m j ≤ dim n)
    (one : ∑ j, ((m j ^ (sources j).1.exponent : ℕ):ℤ)*weights m (fun j => (sources j).1) j = 1)
    (small : ∀ j, (weights m (fun i => (sources i).1) j).natAbs ≤
      2^bezoutBits n (limits n q I x y (overhead C)))
    (hn : 513 ≤ n) (hq : Φ n ≤ q) (fit : k ≤ min x y) (room : q ≤ u*v) :
    Three ((IntegerCode.assemble m sources size one small hn hq fit).batch u v room).1
      (registerWidth n I x y k u v) := by
  let S := fun j => (sources j).1
  let N := fun j => ((sources j).2 u v room).1
  let W := Select.coefficients m (fun j => (S j).exponent)
  let J (j : choices n) : IntegralList.Piece (GroupedCopies.Target I x y k) :=
    let r := Fourier.rank (orders (m j))
    ⟨(S j).products*(r*r),(S j).extra*r,(S j).list.project (IntegralAlgebra.tower (m j)).D,
      (((m j)^(S j).exponent : ℕ):ℤ),W j,
      (S j).list.projection (IntegralAlgebra.tower (m j)).D (S j).multiple⟩
  exact emitted (u:=u) (v:=v) J (fun j => BatchBuilder.project (IntegralAlgebra.tower (m j)).D (N j))
    (fun j => projected (IntegralAlgebra.tower (m j)).D (N j)) (indices n)

end ThinMatmul.BudgetTransfer
