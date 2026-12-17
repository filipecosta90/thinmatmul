import StraightAlgebraFlat
import TraceBudget

/-! Every stored rank contributes its expanded paths. The fallback
input only fills missing positions, it does not select a rank. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ThinMatmul.BudgetTransfer.Flat.Data
open RationalStop.Integer StoppedList ShortListScale SmoothOrders WindowPower
open IntegralAlgebra
variable {n C I x y k m d t N : ℕ} (a : Data I x y k m)

def alphabet (n d : ℕ) := fixedTable a.layout.slots (ratio n d) n a.bs

def powers (n d t : ℕ) (fallback : Input (I^t) (x^t) (y^t)) :=
  data a.layout a.X a.bs (a.wiringCode t fallback) n (ratio n d)

def testWork (n d t : ℕ) (fallback : Input (I^t) (x^t) (y^t)) :=
  bill a.layout.slots t (ratio n d) n a.bs (a.powers n d t fallback) a.X.length

def scores (n d : ℕ) := a.bs.map (panel a.layout.slots (ratio n d) n)

def charge (n d t : ℕ) (fallback : Input (I^t) (x^t) (y^t)) :=
  a.testWork n d t fallback * ((t+1) + (bits a.layout.slots (a.scores n d) t)^2)

/-- Trace a complete expansion, tabulating both signs of every score.
The list of projection matrices has exactly one entry per returned wire. -/
theorem paths (n d t : ℕ) (fallback : Input (I^t) (x^t) (y^t)) :
    let s := a.layout.slots
    let T := compute s t (a.alphabet n d)
    let D := a.powers n d t fallback
    let w := a.wiringCode t fallback
    ∃ h : Good s t T,
      materialize a.layout a.X w T h = D ∧
      (expanded D a.X.length).flatMap Prod.fst = D.wires a.X.length ∧
      ((T.map fun p => ops p.yes + ops p.no).sum + cacheReads s t T) +
        ((expanded D a.X.length).map Prod.snd).sum * lookupCost T = a.testWork n d t fallback ∧
      (AlgebraDots.labels a.layout a.X a.bs w n (ratio n d)).length =
        (D.wires a.X.length).length ∧
      ∀ j : Fin (D.wires a.X.length).length,
        BatchBuilder.Cells.mult (tower m).D (D.scalar a.X.length j) =
          Dense.network (Schedule.fin (Fourier.rank (orders m)))
            (Schedule.fin (Fourier.rank (orders m))) (List.nodup_finRange _) (List.nodup_finRange _)
            (AlgebraDots.projections a.layout a.X a.bs w n (ratio n d) j) := by
  intro s T D w
  unfold T alphabet
  rw [compute_eq]
  refine ⟨good ..,?_,expanded_eq _ _,rfl,AlgebraDots.label_count ..,
    AlgebraDots.projection_network a.layout a.X a.bs w n (ratio n d)⟩
  exact (materialize_eq a.layout a.X w (ratio n d) n a.bs).trans
    (RationalStop.data_eq _ _ _ _ _ _)

private theorem pay (room : 2^t ≤ N) (r : ℕ) : r^t ≤ N^r := by
  refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le t).trans ?_
  rw [←pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left room _

def testDegree (n d : ℕ) :=
  let s := a.layout.slots
  let H := (height s (a.scores n d)).log2 + 3
  (constant a.bs a.X.length * 2 * (1+H^2)) + (a.r + FixedTests.base s * (a.P*a.X.length+4) + 2)

theorem tests_bound (n d : ℕ) (tp : 0 < t) (room : 2^t ≤ N)
    (fallback : Input (I^t) (x^t) (y^t)) : a.charge n d t fallback ≤ N^(a.testDegree n d) := by
  let s := a.layout.slots
  let H := (height s (a.scores n d)).log2 + 3
  have large : 2 ≤ N := (Nat.le_self_pow tp.ne' _).trans room
  have pos : 0 < N := by omega
  have t1 : t+1 ≤ N := Nat.lt_two_pow_self.trans_le room
  have first := FixedTests.fixed s t (ratio n d) n a.bs
    (a.powers n d t fallback) a.X.length
  have ar : a.r^t+1 ≤ 2*N^a.r := by
    have e := Nat.one_le_pow a.r N pos
    have := pay room a.r
    omega
  have bit : bits s (a.scores n d) t ≤ H*N := by
    have u := Nat.le_mul_of_pos_right ((height s (a.scores n d)).log2) pos
    have v := Nat.log2_le_self (t+1)
    unfold H bits
    rw [add_mul]
    omega
  have h : (t+1)+(bits s (a.scores n d) t)^2 ≤ (1+H^2)*N^2 := by
    rw [add_mul,one_mul,←mul_pow]
    exact Nat.add_le_add (t1.trans (Nat.le_self_pow (by decide) _)) (Nat.pow_le_pow_left bit 2)
  unfold charge testDegree
  dsimp only
  rw [pow_add, pow_add N (_ + _) 2, pow_add N a.r _, pow_mul N (FixedTests.base _)]
  refine le_trans (Nat.mul_le_mul (first.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ar)
    (Nat.pow_le_pow_left (pay room _) _))) h) ?_
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left large _)))
  dsimp only [s,H]
  exact le_of_eq (by ring)

end ThinMatmul.BudgetTransfer.Flat.Data
