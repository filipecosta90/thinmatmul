import StraightAlgebraDebitCoeffs

/-! The flattened table supplies the programs used at runtime. Charge
each expanded path for every rank, each score and packet operation,
all path-dependent projection matrices, and the Bézout combination.
The selected fallback is an address for a missing row and is arbitrary
in the principal estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ThinMatmul.BudgetTransfer.Flat.Book
open ShortListScale SmoothOrders StoppedList
variable {n q C L N : ℕ} {ρ : ℝ} (b : Book n)

def testDegree := Finset.univ.sup fun i : DepthIndex n =>
  Finset.univ.sup fun j : choices n => ((b.row i).cell j).2.testDegree n i.val.val

def cap (C N : ℕ) :=
  (SmoothOrders.choices n).card * (N^b.testDegree + 2400*2401*2403^2*N^13) +
    (SmoothOrders.choices n).card * N^(b.labelDegree C) + coefficientCap n C N

def debitAt (h : b.Valid C L ρ) (q : ℕ) (hq : Φ n ≤ q) :=
  let i := select h.large q hq
  let row := b.row i
  let t := copies n q
  fun fallback : Input (row.I^t) (row.x^t) (row.y^t) =>
    (∑ j, ((row.cell j).2.charge n i.val.val t fallback +
      PacketCost.operations n C t * (PacketCost.bits n C t)^2)) +
    (∑ j, (row.cell j).2.labelFee n C i.val.val t fallback) +
    row.coefficientFee C t

theorem debitAt_le (h : b.Valid C L ρ) (hq : Φ n ≤ q) (room : 2^q ≤ N) :
    ∀ fallback, b.debitAt h q hq fallback ≤ b.cap C N := by
  intro fallback
  let i := select h.large q hq
  let row := b.row i
  let t := copies n q
  have p := parameters h.large hq
  have tq : t ≤ q := (ScanCost.cutoff_le_iff (Nat.pow_pos p.positive.1)).mpr
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos p.positive.1))
  have ht := (Nat.pow_le_pow_right (by decide : 0 < 2) tq).trans room
  have tests (j : choices n) : (row.cell j).2.charge n i.val.val t fallback ≤ N^b.testDegree := by
    apply ((row.cell j).2.tests_bound n i.val.val p.positive.2.1 ht fallback).trans
    apply Nat.pow_le_pow_right ((Nat.two_pow_pos _).trans_le room)
    exact le_trans (Finset.le_sup
      (f:=fun j : choices n => (row.cell j).2.testDegree n i.val.val) (Finset.mem_univ j))
      (Finset.le_sup (f:=fun l : DepthIndex n => Finset.univ.sup fun j : choices n =>
        ((b.row l).cell j).2.testDegree n l.val.val) (Finset.mem_univ i))
  obtain ⟨_,op,width⟩ := PacketCost.resources (C:=C) p room
  have graph : PacketCost.operations n C t * (PacketCost.bits n C t)^2 ≤
      2400*2401*2403^2*N^13 :=
    (Nat.mul_le_mul op (Nat.pow_le_pow_left width 2)).trans_eq (by ring)
  have fees := row.coefficient_bound (h.rows i) h.large p (Nat.lt_two_pow_self.le.trans ht)
  refine Nat.add_le_add (Nat.add_le_add ?_ (b.all_labels h room hq fallback)) fees
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => Nat.add_le_add (tests j) graph))
  simp

def debit (h : b.Valid C L ρ) (q : ℕ) :=
  if ok : Φ n ≤ q then
    let i := select h.large q ok
    let row := b.row i
    let t := copies n q
    let s := (h.rows i).fits
    let fallback : Input (row.I^t) (row.x^t) (row.y^t) :=
      (⟨0,pow_pos s.copies _⟩,⟨0,pow_pos (s.nonempty.trans_le (le_min_iff.mp s.fits).1) _⟩,
        ⟨0,pow_pos (s.nonempty.trans_le (le_min_iff.mp s.fits).2) _⟩)
    b.debitAt h q ok fallback
  else 0

theorem debit_le (h : b.Valid C L ρ) (room : 2^q ≤ N) : b.debit h q ≤ b.cap C N := by
  unfold debit
  split
  · exact b.debitAt_le h _ room _
  exact Nat.zero_le _

open Cascade.Compile Cascade.Compile.Poly

theorem cap_poly (C : ℕ) {f : ℕ → ℕ} (h : Poly f) :
    Poly (fun N => b.cap C (f N)) := by
  have e := (constant (bitCap n C)).mul h
  have k := ((constant (commonBits n)).mul e).add (constant 1)
  have j := ((((k.add (constant 1)).mul ((constant 2).mul k)).add
    (constant 1)).mul (constant (SmoothOrders.choices n).card))
  have w := ((k.add j).add (constant (SmoothOrders.choices n).card)).add (constant 2)
  exact (((constant _).mul ((h.power _).add ((constant _).mul (h.power _)))).add
    ((constant _).mul (h.power _))).add
    (((((constant _).mul e).add ((constant _).mul ((constant _).mul
      ((constant _).mul k)))).add (constant _)).mul (w.power 2))

end ThinMatmul.BudgetTransfer.Flat.Book

namespace ThinMatmul.Cascade.Compile
open BudgetTransfer
variable {n n₁ n₂ C L q N m : ℕ}

namespace Station
variable (p : Station n C L)

def debit (q : ℕ) := (Flat.flatten p.cat).debit (Flat.flatten_valid p.cat) q

def debitCap (N : ℕ) := (Flat.flatten p.cat).cap C N

theorem debit_le (h : 2^q ≤ N) : p.debit q ≤ p.debitCap N :=
  (Flat.flatten p.cat).debit_le (Flat.flatten_valid p.cat) h

theorem debit_poly {f : ℕ → ℕ} (h : Poly f) : Poly (fun N => p.debitCap (f N)) :=
  (Flat.flatten p.cat).cap_poly C h

end Station

def debits (a : Station n C L) (b : Station n₁ C L) (c : Station n₂ C L) :
    List Entry → ℕ
  | x::y::z::_ => a.debit x.1 + b.debit y.1 + c.debit z.1
  | _ => 0

theorem debits_le (a : Station n C L) (b : Station n₁ C L) (c : Station n₂ C L)
    {xs : List Entry} (hit : xs ∈ trials 3 m) :
    debits a b c xs ≤ a.debitCap (8*m) + b.debitCap (8*m) + c.debitCap (8*m) := by
  obtain ⟨q,_,_,_,_,xs,rfl,h,_,_,_,_,hit,amp⟩ := unroll hit (N:=8*m) le_rfl
  obtain ⟨r,_,_,_,_,xs,rfl,j,_,_,_,_,hit,amp⟩ := unroll hit amp
  obtain ⟨t,_,_,_,_,xs,rfl,k,_,_,_,_,_,_⟩ := unroll hit amp
  exact Nat.add_le_add (Nat.add_le_add (a.debit_le h) (b.debit_le j)) (c.debit_le k)

def Machine.debits (M : Machine) (N : ℕ) :=
  (M.table.stations.map fun p =>
    ((trials 3 N).map (Compile.debits p.1 p.2.1 p.2.2)).sum).sum

theorem Machine.debits_poly (M : Machine) : Poly M.debits := by
  let F := fun p : Triple M.n M.mid M.bot M.J M.L => fun N : ℕ =>
    (8*N+1)^15 * (p.1.debitCap (8*N) + p.2.1.debitCap (8*N) + p.2.2.debitCap (8*N))
  have e := (Poly.constant 8).mul Poly.linear
  have fee (p : Triple M.n M.mid M.bot M.J M.L) : Poly (F p) :=
    ((e.add (Poly.constant 1)).power 15).mul
      (((p.1.debit_poly e).add (p.2.1.debit_poly e)).add (p.2.2.debit_poly e))
  obtain ⟨k,bound⟩ := Poly.sum M.table.stations F fee
  refine ⟨k,fun N => le_trans ?_ (bound N)⟩
  have len : (trials 3 N).length ≤ (8*N+1)^15 := trials_size 3 N
  unfold Machine.debits
  generalize M.table.stations = l
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add ((sum_bounded _ _ (fun _ hit => debits_le p.1 p.2.1 p.2.2 hit)).trans
      (Nat.mul_le_mul_right _ len)) ih

end ThinMatmul.Cascade.Compile
