import RamPortRaw
namespace ThinMatmul.BudgetTransfer
open ShortListScale SmoothOrders SingleRun IntegralPlain
open WordRAM.Flat.Registers
variable {n q C d t L I x y k u v e r b : ℕ}

local instance : DecidableEq (GroupedCopies.Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def wiringCost (n b : ℕ) :=
  8+(indices n).length*(Wiring.stagePrice b+300)+32

def wiring_pass (m : choices n → ℕ)
    (sources : ∀ j, Emitted (limits n q I x y (overhead C)) I x y k (m j) q)
    (size : ∀ j, 0 < m j ∧ m j ≤ dim n)
    (one : ∑ j, ((m j ^ (sources j).1.exponent : ℕ):ℤ)*weights m (fun j => (sources j).1) j = 1)
    (small : ∀ j, (weights m (fun i => (sources i).1) j).natAbs ≤
      2^bezoutBits n (limits n q I x y (overhead C)))
    (hn : 513 ≤ n) (hq : Φ n ≤ q) (fit : k ≤ min x y) (room : q ≤ u*v)
    (names : ∀ j, NamedRaw b t ((sources j).2 u v room).1)
    (ht : 2304*t ≤ b) (raw : ∀ j, emittedSize (sources j) room ≤ b)
    (hi : I ≤ b) (hx : x ≤ b) (hk : k ≤ b)
    (hm : ∀ j, m j ≤ b) (hp : ∀ j, (sources j).1.products ≤ b) :
    Wiring ((IntegerCode.assemble m sources size one small hn hq fit).batch u v room).1
      (wiringCost n b) := by
  let S := fun j => (sources j).1
  let N := fun j => ((sources j).2 u v room).1
  let W := Select.coefficients m (fun j => (S j).exponent)
  let J (j : choices n) : IntegralList.Piece (GroupedCopies.Target I x y k) :=
    let r := Fourier.rank (orders (m j))
    ⟨(S j).products*(r*r),(S j).extra*r,(S j).list.project (IntegralAlgebra.tower (m j)).D,
      (((m j)^(S j).exponent : ℕ):ℤ),W j,
      (S j).list.projection (IntegralAlgebra.tower (m j)).D (S j).multiple⟩
  exact Wiring.emit (u:=u) (v:=v) J
    (fun j => BatchBuilder.project (IntegralAlgebra.tower (m j)).D (N j))
    (fun j => Wiring.named (IntegralAlgebra.tower (m j)).D (N j) (names j) ht
      (raw j) hi hx hk ((IntegralAlgebra.rank_bound (size j).1).trans (hm j)) (hp j)) (indices n)

end ThinMatmul.BudgetTransfer
