import RamWireFreezePorts
import StraightAlgebraPass

/-! A constructive language of register labels. Its only primitives
are finite ordinals, the unit address, tagged sums and products. Every
lookup uses the bit codec of that language, independently of the
DecidableEq routine bundled with a network. -/
namespace ThinMatmul.WordRAM.Flat.Registers
open Transpose GroupedRect BatchBuilder
open Freeze (Test)
variable {I O J T : Type} {w z : ℕ}

inductive Label : Type → Type 1 where
  | unit : Label Unit
  | ord (n : ℕ) : Label (Fin n)
  | tag {A B : Type} (x : Label A) (y : Label B) : Label (A ⊕ B)
  | product {A B : Type} (x : Label A) (y : Label B) : Label (A × B)

namespace Label
def port : {A : Type} → Label A → Physical.Port A
  | _,.unit => .empty
  | _,.ord n => .fin n
  | _,.tag a b => a.port.plus b.port
  | _,.product a b => a.port.pair b.port

def fee (x : Label I) := Test.allowance x.port

theorem tag_fee (x : Label I) (y : Label J) : (tag x y).fee = x.fee+y.fee+8 := by
  simp only [fee,port,Physical.Port.plus,Test.allowance]
  omega

theorem unit_fee : unit.fee = 24 := by rfl

theorem ord_fee (n : ℕ) : (ord n).fee = 52*n+72 := by
  simp only [fee,port,Physical.Port.fin,Test.allowance]
  omega

theorem product_fee (x : Label I) (y : Label J) :
    (product x y).fee = x.fee+y.fee+8*x.port.width-12 := by
  simp only [fee,port,Physical.Port.pair,Test.allowance]
  omega

def block (d x y : ℕ) := (ord d).product ((ord x).product (ord y))
def grid (u v : ℕ) := (ord u).product (ord v)
def first (d x y u v : ℕ) := (grid u v).product (block d x y)

theorem block_fee (d x y : ℕ) : (block d x y).fee ≤ 256*(d+x+y+1) := by
  simp only [block,product_fee,ord_fee,port,Physical.Port.fin]
  omega

theorem first_fee (d x y u v : ℕ) : (first d x y u v).fee ≤ 512*(d+x+y+u+v+1) := by
  simp only [first,block,grid,product_fee,ord_fee,port,Physical.Port.fin,Physical.Port.pair]
  omega
end Label

def charge (P : Network ℤ I O) := (P.gates.map Gate.cost).sum

structure Alloc (P : Network ℤ I O) (w : ℕ) where
  name : Label P.Reg
  bound : name.fee ≤ w+512*charge P

namespace Alloc
variable {P : Network ℤ I O}
def relax (p : Alloc P w) (h : w ≤ z) : Alloc P z :=
  ⟨p.name,p.bound.trans (Nat.add_le_add_right h _)⟩

def ports (p : Alloc P w) (s : Schedule J) (nd : s.entries.Nodup) (f : J → O) :
    Alloc (Bank.ports P s nd f) w := ⟨p.name,p.bound⟩

theorem charge_trans (P : Network ℤ I O) : charge P.transpose = charge P := by
  have e : Gate.cost ∘ (@Gate.transpose ℤ P.Reg) = Gate.cost := funext Gate.cost_transpose
  simp only [charge,Network.transpose,List.map_map,
    e,List.map_reverse,List.sum_reverse]

def adjoint (p : Alloc P w) : Alloc P.transpose w :=
  ⟨p.name,by rw [charge_trans];exact p.bound⟩

theorem charge_link (P : Network ℤ I O) (Q : Network ℤ O J) :
    charge (Link.link P Q) = charge P+Q.inputs.size+charge Q := by
  simp only [charge,Link.link,List.map_append,List.sum_append,
    Link.move_cost,Link.bridge_cost,Schedule.size]

def link {Q : Network ℤ O J} (p : Alloc P w) (q : Alloc Q z) :
    Alloc (Link.link P Q) (w+z+8) :=
  ⟨.tag p.name q.name,by
    change (p.name.tag q.name).fee ≤ _
    rw [Label.tag_fee,charge_link]
    have := p.bound
    have := q.bound
    omega⟩

def graft {Q : Network ℤ J T} (p : Alloc P w) (q : Alloc Q z) (f : J → O) :
    Alloc (Bank.graft P Q f) (w+z+8) :=
  let a := link (ports p Q.inputs Q.inDistinct f) q
  ⟨a.name,a.bound⟩

/-- A projected replacement row allocates fresh tags. The bridge
already has a charged instruction for each fresh input. -/
def fresh (p : Alloc P w) (Q : Network ℤ J T) (q : Label Q.Reg) (f : J → O)
    (h : q.fee+8 ≤ 512*Q.inputs.size) : Alloc (Bank.graft P Q f) w :=
  ⟨.tag p.name q,by
    change (p.name.tag q).fee ≤ w+512*charge (Link.link (Bank.ports P Q.inputs Q.inDistinct f) Q)
    rw [Label.tag_fee,charge_link]
    change p.name.fee+q.fee+8 ≤ w+512*(charge P+Q.inputs.size+charge Q)
    have := p.bound
    omega⟩

def initial [DecidableEq I] (s : Schedule I) (nd : s.entries.Nodup) (x : Label I) :
    Alloc (start s nd) (x.fee+32) :=
  ⟨.tag x .unit,by
    change (x.tag .unit).fee ≤ _
    rw [Label.tag_fee,Label.unit_fee]
    omega⟩

def forked [DecidableEq I] (s : Schedule I) (nd : s.entries.Nodup) (x : Label I)
    {Q : Network ℤ I T} (p : Alloc P w) (q : Alloc Q z)
    (t : Schedule J) (nt : t.entries.Nodup) (f : J → O ⊕ T) :
    Alloc (fork s nd P Q t nt f) (x.fee+32+w+8+z+8) :=
  ports (graft (graft (initial s nd x) p Sum.inl) q (Sum.inl ∘ Sum.inl)) _ _ _

def lowered (p : Alloc P w) : Alloc (IntegerGates.lower P) (w+32) :=
  ⟨.tag p.name .unit,by
    change (p.name.tag .unit).fee ≤ _
    rw [Label.tag_fee,Label.unit_fee]
    have a : charge P ≤ charge (IntegerGates.lower P) := (SparseClears.charge P.gates).1
    have := p.bound
    omega⟩

end Alloc
end ThinMatmul.WordRAM.Flat.Registers


namespace ThinMatmul.WordRAM.Flat.Registers.Label
/-- Charge the actual description: one symbol per constructor,
and one symbol per unit in the finite ordinal bound. -/
def symbols : {I : Type} → Label I → ℕ
  | _,.unit => 1
  | _,.ord n => n+1
  | _,.tag a b => a.symbols+b.symbols+1
  | _,.product a b => a.symbols+b.symbols+1

theorem symbols_le {I : Type} (x : Label I) : 4*x.symbols+20 ≤ x.fee := by
  induction x with
  | unit => rw [unit_fee,symbols]
  | ord n => rw [ord_fee,symbols];omega
  | tag a b ih jh => rw [tag_fee,symbols];omega
  | product a b ih jh =>
    rw [product_fee,symbols]
    omega

end ThinMatmul.WordRAM.Flat.Registers.Label
