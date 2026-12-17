import RamReduce

/-! Actual numeric multiplication table supplied to the chip. The
presentation is just the modulus and a list of polynomial coefficients.
All intermediate products and accumulators have at most twice the
coefficient bit width, even when the coefficient is a full field word. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Straight (Grid MM)
namespace Monic
variable {p r n s g h C a b c : ℕ}



def table (p r : ℕ) (Q : List ℕ) :=
  let B := powers p r Q r
  tabulate (r*r) fun k => strands (width p)
    (List.ofFn fun j : Fin r => coord B (k/r+k%r) j.val % p)

theorem table_ok (hp : 2 ≤ p) (r : ℕ) (Q : List ℕ) :
    Presented (digits hp r) (op p r Q) (table p r Q) := by
  intro i hi j hj
  rw [digits_len] at hi hj ⊢
  rw [table,read_cell (pair_lt hi hj),(unpair hj).1,(unpair hj).2,
    source,digits_base hp (⟨i,hi⟩ : Fin r),digits_base hp (⟨j,hj⟩ : Fin r),
    op_basis,digits_load]
  simp only [rows,vector,ZMod.val_natCast]

def arithmetic (hp : 2 ≤ p) (r : ℕ) (Q : List ℕ) : Instance (digits hp r) :=
  ⟨op p r Q,table p r Q,table_ok hp r Q⟩

theorem residue_bound (hp : 2 ≤ p) (Q : List ℕ) (n : ℕ) (i j : ℕ)
    (hi : i < r+n) (hj : j < r) : coord (powers p r Q n) i j < p := by
  induction n generalizing i with
  | zero =>
    simp only [Nat.add_zero] at hi
    simp only [powers,coord,unitRows,fetchRow,List.getElem?_map,
      List.getElem?_range hi,Option.map_some,Option.getD_some,read_cell hj]
    split <;> omega
  | succ n ih =>
    by_cases old : i < r+n
    · rw [powers,coord,fetchRow,List.getElem?_append_left (by rw [powers_length];exact old)]
      exact ih i old
    rw [show i = r+n by omega,powers,coord,fetchRow,List.getElem?_append_right
      (by rw [powers_length]),powers_length,Nat.sub_self]
    change lookup (next p r Q (powers p r Q n) n) j < p
    rw [next,read_cell hj]
    exact Nat.mod_lt _ (by omega)

theorem step_bound (hp : 2 ≤ p) (Q : List ℕ) (rep : ∀ i < r, lookup Q i < p)
    (n : ℕ) (i j : Fin r) :
    partialSum p Q (powers p r Q n) n j.val i.val +
      lookup Q i.val * coord (powers p r Q n) (n+i.val) j.val < 2^(2*width p) := by
  have e := partial_reduced (by omega : 0 < p) Q (powers p r Q n) n j.val i.val
  have b := residue_bound hp Q n (n+i.val) j.val (by omega) j.isLt
  have u := Nat.mul_le_mul (rep i.val i.isLt).le (show
    coord (powers p r Q n) (n+i.val) j.val ≤ p-1 by omega)
  have z : p*(p-1) + p = p*p := by rw [← Nat.mul_succ];congr 1;omega
  rw [two_mul,pow_add]
  exact Nat.lt_of_lt_of_le (by omega : _ < p*p)
    (Nat.mul_le_mul (width_bounds hp).1 (width_bounds hp).1)

variable {K : Type} [CommRing K]

def evaluate (φ : ZMod p →+* K) (θ : K) (r : ℕ) : V p r →+ K where
  toFun := value φ θ
  map_zero' := by simp [value]
  map_add' x y := by simp [value,add_mul,Finset.sum_add_distrib]

theorem field_result (hp : 2 ≤ p) (φ : ZMod p →+* K) (θ : K) (Q : List ℕ)
    (root : Root φ θ Q r) (x : Grid a b → V p r) (y : Grid b c → V p r) (o : Grid a c) :
    value φ θ (PackedRam.matrix (bi (arithmetic hp r Q).op) x y o) =
      ((List.finRange b).map fun j => value φ θ (x (o.1,j)) * value φ θ (y (j,o.2))).sum := by
  let m := fun j => op p r Q (x (o.1,j)) (y (j,o.2))
  change evaluate φ θ r ((List.finRange b).map m).sum = _
  rw [← List.sum_map_hom]
  exact congrArg List.sum (List.map_congr_left fun i _ =>
    value_mul (by omega : 0 < p) φ θ Q root _ _)

def prepare (r : ℕ) := 128*(r^2 + r^3)

theorem prepare_bound (hh : 0 < h) (budget : 2^(16*h) ≤ a*c)
    (fit : r*width p ≤ C*h) :
    prepare r ≤ 128*(C*C+C*C*C) * (a*blocks c (lanes h (r*width p))) := by
  have lo : r ≤ C*2^h := (Nat.le_mul_of_pos_right r
      (by unfold PackedRam.width;omega : 0 < width p)).trans
    (fit.trans (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=h)).le))
  have cost (i : ℕ) (hi : i ≤ 5) :
      r^i ≤ C^i * (a*blocks c (lanes h (r*width p))) := by
    refine (Nat.pow_le_pow_left lo i).trans ?_
    rw [mul_pow,← pow_mul,mul_comm h]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right h hi)).trans (minimum_area hh _ budget))
  unfold prepare
  rw [mul_assoc 128,add_mul]
  simpa [pow_succ] using Nat.mul_le_mul_left 128 (Nat.add_le_add (cost 2 (by decide)) (cost 3 (by decide)))

end Monic
end ThinMatmul.WordRAM
