import StraightMapMerge
import IntegralHeight
import OrderSupply
import ThinMatmul.CoordinateBatchHeight

/-!
# Addition and subtraction networks for a three-run list

One cleared list is supplied over each simultaneous Fourier algebra.
The list and the Bézout combination are fixed before the number of
input arrays is chosen. Only the decoder pays for the Bézout scalars.
-/
namespace ThinMatmul.IntegralPlain
open SmoothOrders Population SingleRun IntegralList IntegralAlgebra
open GroupedRect.Combine GroupedCopies IntegerGates
noncomputable section

structure Budget where
  products : ℕ
  extra : ℕ
  exponent : ℕ
  allowed : ℕ → ℕ → Prop
  first : ℕ → ℕ → ℕ
  right : ℕ
  decode : ℕ
  leftBits : ℕ
  rightBits : ℕ
  outputBits : ℕ

variable {I x y z n d M m u v : ℕ} {B : Budget}
local instance : DecidableEq (Target I x y z).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

structure Source (B : Budget) (I x y z m : ℕ) where
  products : ℕ
  extra : ℕ
  exponent : ℕ
  terms : products ≤ B.products
  rows : extra ≤ B.extra
  power : exponent ≤ B.exponent
  list : ListForm (E m) (Target I x y z) products extra
  multiple : list.multiple (tower m).D.embed ((m^exponent : ℕ) : ℤ)
  maps : ∀ u v, B.allowed u v → ∃ C : Batch list u v,
    CoordinateBatchHeight.Heights (tower m).D C B.leftBits B.rightBits B.outputBits ∧
    C.first.cost ≤ B.first u v ∧ C.right.cost ≤ B.right ∧ C.decode.cost ≤ B.decode

def Source.piece (D : Source B I x y z m) (c : ℤ) : Piece (Target I x y z) :=
  let a := Fourier.rank (orders m)
  ⟨D.products*(a*a),D.extra*a,D.list.project (tower m).D,((m^D.exponent : ℕ):ℤ),c,
    D.list.projection (tower m).D D.multiple⟩

def dim (n : ℕ) := 2^commonBits n
def bezoutBits (n : ℕ) (B : Budget) := 28*ell n + 2*(commonBits n * B.exponent)
def decodeBits (n : ℕ) (B : Budget) := max (B.outputBits+dim n) (bezoutBits n B)
def firstCost (n : ℕ) (B : Budget) (u v : ℕ) := B.first u v * (10*(dim n)^2)
def rightCost (n : ℕ) (B : Budget) := B.right * (10*(dim n)^2)
def decodeCost (n : ℕ) (B : Budget) (I x z : ℕ) :=
  (B.decode+B.products+I*(x*z)) * (20*(dim n)^3)

private theorem grow {R : Type} {gs : List (Transpose.Gate ℤ R)} {s t : ℕ}
    (h : Bounded gs s) (le : s ≤ t) : Bounded gs t :=
  fun c i hi => (h c i hi).trans (Nat.pow_le_pow_right (by decide) le)

theorem Source.network (D : Source B I x y z m) (c : ℤ)
    (hm : 0 < m) (size : m ≤ dim n) (ok : B.allowed u v) :
    ∃ C : Batch (D.piece c).list u v,
      Heights C (B.leftBits+dim n) (B.rightBits+dim n) (decodeBits n B) ∧
      C.first.cost ≤ firstCost n B u v ∧ C.right.cost ≤ rightCost n B ∧
      C.decode.cost ≤ decodeCost n B I x z := by
  obtain ⟨P,hp,h₁,h₂,h₃⟩ := D.maps u v ok
  obtain ⟨C,hc,l,r,o⟩ := BatchBuilder.projection (tower m).D P
    (tower_product m) (tower_one m) hp
  have small := (rank_bound hm).trans size
  have sq := Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left small 2)
  refine ⟨C,⟨grow hc.1 (Nat.add_le_add_left small _),
    grow hc.2.1 (Nat.add_le_add_left small _),
    grow hc.2.2 ((Nat.add_le_add_left small _).trans (le_max_left ..))⟩,
    l.trans (Nat.mul_le_mul h₁ sq),r.trans (Nat.mul_le_mul h₂ sq),o.trans ?_⟩
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add h₃ D.terms) _)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 3))

/-- The common rows occur once in the merged first dictionary. -/
structure Compiled (n : ℕ) (B : Budget) (ps : List (Piece (Target I x y z))) : Prop where
  count : ps.length = (choices n).card
  weight_one : weight ps = 1
  exact_list : (merge ps).multiple id 1
  coefficients : ∀ p ∈ ps, p.coefficient.natAbs ≤ 2^bezoutBits n B
  terms : (ps.map Piece.products).sum ≤ (choices n).card * (B.products*(dim n*dim n))
  extra : (ps.map Piece.extra).sum ≤ (choices n).card * (B.extra*dim n)
  networks : ∀ u v, B.allowed u v → ∃ C : Batch (merge ps) u v,
    Plain C.first.gates ∧ Plain C.right.gates ∧ Plain C.decode.gates ∧
    C.first.cost ≤ (2*(B.leftBits+dim n)+2) *
      ((choices n).card * firstCost n B u v + ((choices n).card+1)*(u*v*(I*(x*y)))) ∧
    C.right.cost ≤ (2*(B.rightBits+dim n)+2) *
      ((choices n).card * rightCost n B + ((choices n).card+1)*(I*(y*z))) ∧
    C.decode.cost ≤ (2*decodeBits n B+2) *
      ((choices n).card * decodeCost n B I x z + (choices n).card*(4*(I*(x*z))))

private theorem list_bound {α : Type} {k : ℕ} (l : List α) (f : α → ℕ)
    (h : ∀ p ∈ l, f p ≤ k) : (l.map f).sum ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ k]
    exact Nat.add_le_add (h p List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem p hq))

theorem compile (m : choices n → ℕ) (D : ∀ j, Source B I x y z (m j))
    (size : ∀ j, 0 < m j ∧ m j ≤ dim n)
    (c : choices n → ℤ) (one : ∑ j, ((m j ^ (D j).exponent : ℕ):ℤ)*c j = 1)
    (small : ∀ j, (c j).natAbs ≤ 2^bezoutBits n B) :
    Compiled n B ((Finset.univ.sort (· ≤ ·)).map fun j => (D j).piece (c j)) := by
  classical
  let ps := (Finset.univ.sort (· ≤ ·)).map fun j => (D j).piece (c j)
  have len : ps.length = (choices n).card := by simp [ps]
  have weight_one : weight ps = 1 := by
    unfold ps
    rw [weight,ScanCircuit.sumOn,List.map_map]
    refine (List.Perm.sum_eq ((Finset.sort_perm_toList _ _).map _)).trans ?_
    rw [Finset.sum_map_toList]
    simpa only [Function.comp_def,Source.piece,mul_comm] using one
  have coef : ∀ p ∈ ps, p.coefficient.natAbs ≤ 2^bezoutBits n B := by
    intro p hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact small j
  have rank (j) := (rank_bound (size j).1).trans (size j).2
  refine ⟨len,weight_one,by rw [← weight_one]; exact combined ps,coef,?_,?_,?_⟩
  · rw [← len]
    apply list_bound
    intro p hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact Nat.mul_le_mul (D j).terms (Nat.mul_le_mul (rank j) (rank j))
  · rw [← len]
    apply list_bound
    intro p hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact Nat.mul_le_mul (D j).rows (rank j)
  intro u v ok
  let indices := (Finset.univ : Finset (choices n)).sort (· ≤ ·)
  let piece := fun j => (D j).piece (c j)
  have bound (j) (hj : j ∈ indices) : (piece j).coefficient.natAbs ≤ 2^decodeBits n B :=
    (coef _ (List.mem_map.mpr ⟨j,hj,rfl⟩)).trans (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  choose C ready using fun j => (D j).network (c j) (size j).1 (size j).2 ok
  refine ⟨BatchBuilder.plainMap piece C indices,?_⟩
  have result := BatchBuilder.plainMap_spec piece C indices (firstCost n B u v)
    (rightCost n B) (decodeCost n B I x z) _ _ _ bound (fun j _ => ready j)
  have count : indices.length = (choices n).card := by simpa only [ps,List.length_map] using len
  simp only [count] at result
  exact result

/-- Supply only the cleared algebra networks at admissible orders.
The three-run schedule provides the orders and the bounded coefficients. -/
theorem three_run (a : Three n d M) (hn : 513 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5)
    (make : ∀ (p : choices n) (m : ℕ) (w : needed n a.lists → ℕ),
      Reserved n (2^maxBits n) (lengthAt n a.lists) p.val m w → m ≤ 2^commonBits n →
      (let f := charge (paddedAt w)
       ((transforms n a.lists).map f).sum + 2*d*(f (2^n)+f (2^(n+1))) ≤ 11620*(n*d)) →
      Nonempty (Source B I x y z m)) :
    ∃ ps : List (Piece (Target I x y z)), Compiled n B ps := by
  classical
  obtain ⟨m,w,spec,cap,volume,bezout⟩ := three_run_orders a hn hm hd hu
  let D := fun j => Classical.choice (make j (m j) (w j) (spec j) (cap j) (volume j))
  obtain ⟨c,one,small⟩ := bezout (fun j => (D j).exponent) B.exponent (fun j => (D j).power)
  exact ⟨_,compile m D (fun j => ⟨(spec j).1,cap j⟩) c one small⟩

end
end ThinMatmul.IntegralPlain
