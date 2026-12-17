import StraightCatalogBase

/-! Integer projection and Bézout synthesis for the specific generated
batch. Both numerical bounds are proved on the returned program. -/
set_option autoImplicit false
set_option maxHeartbeats 300000

set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer
open ShortListScale SmoothOrders SingleRun IntegralPlain
open GroupedRect.Combine GroupedCopies IntegerGates IntegralList

variable {n q C d I x y k : ℕ} {A : ℝ}

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

structure IntegerCode (n q I x y k : ℕ) (A : ℝ) where
  r : ℕ
  e : ℕ
  list : ListForm ℤ (Target I x y k) r e
  valid : list.multiple id 1
  terms : (r:ℝ) ≤ area I x y * factor A q
  rows : (e:ℝ) ≤ area I x y * factor A (Φ n) * savingFactor n q
  batch : ∀ u v, q ≤ u*v → {G : Batch list u v //
    Plain G.first.gates ∧ Plain G.right.gates ∧ Plain G.decode.gates ∧
    (G.first.cost:ℝ) ≤ (u:ℝ)*v*area I x y*factor A (Φ n) ∧
    (G.right.cost:ℝ)+G.decode.cost ≤ area I x y*factor A q}

theorem IntegerCode.cost (g : IntegerCode n q I x y k A) : PlainCosts n q A g.list :=
  ⟨g.terms,g.rows,fun u v room => ⟨(g.batch u v room).1,(g.batch u v room).2⟩⟩

structure Funded (B : Budget) (n q I x y k : ℕ) where
  ps : List (Piece (Target I x y k))
  ok : Compiled n B ps
  networks : ∀ u v, q ≤ u*v → {G : Batch (merge ps) u v //
    Plain G.first.gates ∧ Plain G.right.gates ∧ Plain G.decode.gates ∧
    G.first.cost ≤ (2*(B.leftBits+dim n)+2) *
      ((choices n).card * firstCost n B u v + ((choices n).card+1)*(u*v*(I*(x*y)))) ∧
    G.right.cost ≤ (2*(B.rightBits+dim n)+2) *
      ((choices n).card * rightCost n B + ((choices n).card+1)*(I*(y*k))) ∧
    G.decode.cost ≤ (2*decodeBits n B+2) *
      ((choices n).card * decodeCost n B I x k + (choices n).card*(4*(I*(x*k))))}

def Funded.make (m : choices n → ℕ)
    (sources : ∀ j, Emitted (limits n q I x y (overhead C)) I x y k (m j) q)
    (size : ∀ j, 0 < m j ∧ m j ≤ dim n)
    (one : ∑ j, ((m j ^ (sources j).1.exponent : ℕ):ℤ)*weights m (fun j => (sources j).1) j = 1)
    (small : ∀ j, (weights m (fun i => (sources i).1) j).natAbs ≤ 2^bezoutBits n (limits n q I x y (overhead C))) :
    Funded (limits n q I x y (overhead C)) n q I x y k := by
  let S := fun j => (sources j).1
  have ok := IntegralPlain.compile m S size (weights m S) one small
  let W := Select.coefficients m (fun j => (S j).exponent)
  let J (j : choices n) : Piece (Target I x y k) :=
    let r := Fourier.rank (orders (m j))
    ⟨(S j).products*(r*r),(S j).extra*r,(S j).list.project (IntegralAlgebra.tower (m j)).D,
      (((m j)^(S j).exponent : ℕ):ℤ),W j,
      (S j).list.projection (IntegralAlgebra.tower (m j)).D (S j).multiple⟩
  refine ⟨(indices n).map J,ok,?_⟩
  intro u v room
  let N := fun j => ((sources j).2 u v room).1
  have good : ∀ j, (S j).Good (N j) := fun j => ((sources j).2 u v room).2
  refine ⟨BatchBuilder.plainMap J
    (fun j => BatchBuilder.project (IntegralAlgebra.tower (m j)).D (N j)) (indices n),?_⟩
  have len : (indices n).length = (choices n).card := by simp [indices]
  have h := Source.fuse_spec m S (weights m S) N (indices n) size small good
  simp only [len] at h
  exact h

def IntegerCode.promote (S : Funded (limits n q I x y (overhead C)) n q I x y k)
    (hn : 513 ≤ n) (hq : Φ n ≤ q) (fit : k ≤ min x y) : IntegerCode n q I x y k (finalCost C) := by
  have ha := (Nat.cast_nonneg (α := ℝ) _).trans (overhead_big C)
  have bill := plain_cost hn hq ha fit S.ok
  refine ⟨_,_,merge S.ps,S.ok.exact_list,bill.terms,bill.extra,?_⟩
  intro u v room
  obtain ⟨G,xg,yg,zg,h⟩ := S.networks u v room
  refine ⟨G,xg,yg,zg,?_⟩
  have eq : weightedLimits n q I x y (overhead C) (savingFactor n q) 1 =
      limits n q I x y (overhead C) := by simp [weightedLimits,limits]
  have cap := weighted_network (S:=savingFactor n q) (F:=1) le_rfl hn hq ha fit u v
    G.first.cost G.right.cost G.decode.cost (by rw [eq]; exact h)
  rw [mul_one] at cap
  exact cap

def IntegerCode.assemble (m : choices n → ℕ)
    (sources : ∀ j, Emitted (limits n q I x y (overhead C)) I x y k (m j) q)
    (size : ∀ j, 0 < m j ∧ m j ≤ dim n)
    (one : ∑ j, ((m j ^ (sources j).1.exponent : ℕ):ℤ)*weights m (fun j => (sources j).1) j = 1)
    (small : ∀ j, (weights m (fun i => (sources i).1) j).natAbs ≤
      2^bezoutBits n (limits n q I x y (overhead C)))
    (hn : 513 ≤ n) (hq : Φ n ≤ q) (fit : k ≤ min x y) :
    IntegerCode n q I x y k (finalCost C) :=
  promote (Funded.make m sources size one small) hn hq fit

end ThinMatmul.BudgetTransfer
