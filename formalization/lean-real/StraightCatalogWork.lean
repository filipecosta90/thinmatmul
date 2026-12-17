import StraightCatalogTests

/-! An integer alphabet for every entry and one simultaneous polynomial
bound for the entire finite catalog. The charged operations are the
score computations, cache and stopping-table lookups, and the packet
search's candidate arithmetic. Coefficient projection and register
manipulation are separate. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ThinMatmul.BudgetTransfer
open RationalStop.Integer StoppedList ShortListScale SmoothOrders WindowPower
open Aspect.Scale (eraseSteps)
variable {n C I x y k m d t L q N : ℕ} {ρ : ℝ}

namespace FixedSeed
variable (f : FixedSeed n d I x y k C m)

/-- The fixed alphabet, with both signs tabulated. -/
def alphabet := fixedTable f.seed.layout.slots (ratio n d) n f.bands

def tests := f.bands.map (panel f.seed.layout.slots (ratio n d) n)

def powerTable (t : ℕ) (dummy : Input (I^t) (x^t) (y^t)) :=
  data f.seed.layout (eraseSteps f.seed.X) f.bands (f.seed.wiringCode t dummy) n (ratio n d)

def testWork (t : ℕ) (dummy : Input (I^t) (x^t) (y^t)) :=
  bill f.seed.layout.slots t (ratio n d) n f.bands (f.powerTable t dummy) f.seed.X.length

/-- One unit per letter of a compared key, and a quadratic width
allowance per elementary integer operation. -/
def charge (t : ℕ) (dummy : Input (I^t) (x^t) (y^t)) :=
  f.testWork t dummy * ((t+1) + (bits f.seed.layout.slots f.tests t)^2)

theorem exact (t : ℕ) (dummy : Input (I^t) (x^t) (y^t)) :
    let s := f.seed.layout.slots
    let T := compute s t f.alphabet
    let fs := eraseSteps f.seed.X
    ∃ h : Good s t T,
      let D := materialize f.seed.layout fs (f.seed.wiringCode t dummy) T h
      D = f.powerTable t dummy ∧
      (expanded D fs.length).flatMap Prod.fst = (f.powerTable t dummy).wires fs.length ∧
      ((T.map fun p => ops p.yes + ops p.no).sum + cacheReads s t T) +
        ((expanded D fs.length).map Prod.snd).sum * lookupCost T = f.testWork t dummy := by
  simp only [alphabet,compute_eq]
  refine ⟨good ..,?_⟩
  have e := (materialize_eq f.seed.layout (eraseSteps f.seed.X)
    (f.seed.wiringCode t dummy) (ratio n d) n f.bands).trans
      (RationalStop.data_eq _ _ _ _ _ _)
  rw [e]
  simp only [expanded_eq,powerTable,testWork,bill,eraseSteps,List.length_map,and_self]

def degree :=
  let a := f.seed
  let e := constant f.bands a.X.length + (a.r+1) +
    FixedTests.base a.layout.slots * (a.P*a.X.length+4)
  let h := (height a.layout.slots f.tests).log2+4
  e+(2*h+1)

private theorem pow_bound (room : 2^t ≤ N) (r : ℕ) : r^t ≤ N^r := by
  refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le t).trans ?_
  rw [←pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left room _

private theorem constant_bound (large : 2 ≤ N) (r : ℕ) : r ≤ N^r :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left large _)

private theorem bump (large : 2 ≤ N) (r : ℕ) : N^r+N^r ≤ N^(r+1) := by
  rw [←two_mul,pow_succ']
  exact Nat.mul_le_mul_right _ large

private theorem precision {S : Type} (s : Schedule S) (l : List (Panel S))
    (large : 2 ≤ N) (room : 2^t ≤ N) :
    (t+1) + (bits s l t)^2 ≤ N^(2*((height s l).log2+4)+1) := by
  let h := (height s l).log2+4
  have p : 0 < N := by omega
  have t1 : t+1 ≤ N := Nat.lt_two_pow_self.trans_le room
  have t2 : t+1 ≤ N^(h-1) := t1.trans (Nat.le_self_pow (by unfold h; omega) _)
  have q : bits s l t ≤ N^h := by
    have z := constant_bound large (h-1)
    have a := Nat.log2_le_self (t+1)
    have b := bump large (h-1)
    rw [Nat.sub_add_cancel (by unfold h;omega)] at b
    unfold bits h at *
    omega
  apply le_trans _ (bump large _)
  rw [mul_comm 2 h,pow_mul]
  exact Nat.add_le_add (t1.trans ((Nat.le_self_pow (by unfold h;omega) N).trans
    (Nat.le_self_pow (by decide) _))) (Nat.pow_le_pow_left q _)

theorem polynomial (tp : 0 < t) (room : 2^t ≤ N)
    (dummy : Input (I^t) (x^t) (y^t)) : f.charge t dummy ≤ N^f.degree := by
  have large : 2 ≤ N := (Nat.le_self_pow tp.ne' _).trans room
  have pos : 0 < N := by omega
  have first := FixedTests.fixed f.seed.layout.slots t (ratio n d) n f.bands
    (f.powerTable t dummy) f.seed.X.length
  have ar : f.seed.r^t+1 ≤ N^(f.seed.r+1) :=
    (Nat.add_le_add (pow_bound room f.seed.r) (Nat.one_le_pow _ _ pos)).trans (bump large _)
  unfold charge degree
  dsimp only
  rw [pow_add,pow_add,pow_add, pow_mul N (FixedTests.base _)]
  apply Nat.mul_le_mul _ (precision _ _ large room)
  exact first.trans (Nat.mul_le_mul (Nat.mul_le_mul (constant_bound large _) ar)
    (Nat.pow_le_pow_left (pow_bound room _) _))

end FixedSeed

namespace Catalog
variable (c : Catalog n C L ρ)

def testDegree := Finset.univ.sup fun i : DepthIndex n =>
  Finset.univ.sup fun j : choices n => ((c.row i).data j).degree

theorem test_bound (room : 2^q ≤ N) (hq : Φ n ≤ q) (j : choices n) :
    let f := (c.row (c.select q hq)).data j
    let t := copies n q
    ∀ dummy, f.charge t dummy ≤ N^c.testDegree := by
  intro f t dummy
  have p := parameters c.large hq
  have tq : t ≤ q := (ScanCost.cutoff_le_iff (Nat.pow_pos p.positive.1)).mpr
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos p.positive.1))
  have ht := (Nat.pow_le_pow_right (by decide : 0 < 2) tq).trans room
  apply (f.polynomial p.positive.2.1 ht dummy).trans
  apply Nat.pow_le_pow_right ((Nat.two_pow_pos _).trans_le room)
  exact le_trans (Finset.le_sup (f:=fun j : choices n => ((c.row (c.select q hq)).data j).degree)
    (Finset.mem_univ j)) (Finset.le_sup (f:=fun i : DepthIndex n =>
      Finset.univ.sup fun j : choices n => ((c.row i).data j).degree) (Finset.mem_univ _))

/-- Summing the two charges over all moduli requires no sharing between
them. The degree and the leading coefficient are fixed before q. -/
theorem tests_and_packets (room : 2^q ≤ N) (hq : Φ n ≤ q) :
    let row := c.row (c.select q hq)
    let t := copies n q
    ∀ dummy : Input (row.I^t) (row.x^t) (row.y^t),
      (∑ j, ((row.data j).charge t dummy +
        PacketCost.operations n C t * (PacketCost.bits n C t)^2)) ≤
      (choices n).card * (N^c.testDegree + 2400*2401*2403^2*N^13) := by
  intro row t dummy
  obtain ⟨_,op,h⟩ := PacketCost.resources (C:=C) (parameters c.large hq) room
  have graph : PacketCost.operations n C t * (PacketCost.bits n C t)^2 ≤
      2400*2401*2403^2*N^13 :=
    (Nat.mul_le_mul op (Nat.pow_le_pow_left h 2)).trans_eq (by ring)
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    Nat.add_le_add (c.test_bound room hq j dummy) graph))
  simp

end Catalog
end ThinMatmul.BudgetTransfer
