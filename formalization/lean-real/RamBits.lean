import ThinMatmul.PackedRam
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! A unary image of binary digits can be evaluated by adding entries
of explicit address tables, one per contiguous piece. The same
decomposition applies to the multiplicative table on pairs of pieces. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}


def scan [AddCommMonoid A] (n : ℕ) (f : ℕ → A) (x : ℕ) :=
  ∑ i ∈ range n, if x.testBit i then f i else 0

section
variable [AddCommMonoid A] [AddCommMonoid B]

theorem scan_split (x y : ℕ) (lo : x < 2^s) (f : ℕ → A) :
    scan (s+t) f (2^s*y+x) = scan s f x + scan t (fun i => f (s+i)) y := by
  unfold scan
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.testBit_two_pow_mul_add _ lo,ite_eq_left (Finset.mem_range.mp hi)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Nat.testBit_two_pow_mul_add _ lo,ite_eq_right (by omega : ¬ s+i < s),Nat.add_sub_cancel_left]

theorem scan_congr {f g : ℕ → A} (x : ℕ) (eq : ∀ j < s, f j = g j) :
    scan s f x = scan s g x := by
  apply Finset.sum_congr rfl
  intro i h
  rw [eq _ (Finset.mem_range.mp h)]

theorem scan_sum (x : ℕ) (f : ℕ → A) :
    scan s f x = PackedRam.sum s (fun j => if x.testBit j then f j else 0) := by
  induction s with
  | zero => simp [scan,PackedRam.sum]
  | succ s ih =>
    unfold scan at *
    rw [Finset.sum_range_succ,PackedRam.sum,ih]

theorem scan_single (s i x : ℕ) (hi : i < s) (y : A) :
    scan s (fun j => if j = i then y else 0) x = if x.testBit i then y else 0 := by
  unfold scan
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · simp
  intro j _ ne
  simp [ne]

theorem scan_map (φ : A →+ B) (x : ℕ) (f : ℕ → A) :
    φ (scan s f x) = scan s (fun i => φ (f i)) x := by
  simp [scan,map_sum,apply_ite φ]

theorem scan_grow (f : ℕ → A) (x : ℕ) (size : x < 2^n) (h : n ≤ N) :
    scan N f x = scan n f x := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold scan
  rw [Finset.sum_range_add]
  have e : ∀ i, x.testBit (n+i) = false :=
    fun i => Nat.testBit_lt_two_pow (size.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [e]

def slice (h i x : ℕ) := x / 2^(i*h) % 2^h

theorem slice_bits (x i : ℕ) {j : ℕ} (hj : j < h) :
    (slice h i x).testBit j = x.testBit (i*h+j) := by
  simp [slice,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,hj,Nat.add_comm j]

theorem slice_bound (h i x : ℕ) : slice h i x < 2^h := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem scan_parts (f : ℕ → A) (x : ℕ) :
    scan (C*h) f x =
      ∑ i ∈ range C, scan h (fun j => f (i*h+j)) (slice h i x) := by
  induction C with
  | zero => simp [scan]
  | succ C ih =>
    rw [Nat.succ_mul,scan,Finset.sum_range_add,Finset.sum_range_succ]
    rw [← ih,scan]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [slice_bits _ _ (Finset.mem_range.mp hi)]

theorem scan_tiled (f : ℕ → A) (x : ℕ) (size : x < 2^n) (fit : n ≤ C*h) :
    ∑ i ∈ range C, scan h (fun j => f (i*h+j)) (slice h i x) = scan n f x :=
  (scan_parts f x).symm.trans (scan_grow f x size fit)

end

def tabulate (n : ℕ) (f : ℕ → ℕ) := (List.range n).map f

def lookup (T : List ℕ) (i : ℕ) := T[i]?.getD 0

@[simp] theorem length_tabulate (n : ℕ) (f : ℕ → ℕ) : (tabulate n f).length = n := by
  simp [tabulate]

theorem read_cell {f : ℕ → ℕ} {i : ℕ} (hi : i < n) :
    lookup (tabulate n f) i = f i := by
  simp [lookup,tabulate,List.getElem?_range hi]

theorem unpair {i j : ℕ} (hj : j < m) :
    (i*m+j)/m = i ∧ (i*m+j)%m = j := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm,Nat.div_eq_of_lt hj,
    zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]
  trivial

def scatterTable (h C : ℕ) (f : ℕ → ℕ) :=
  tabulate (C * 2^h) fun i => scan h (fun j => f (i / 2^h*h+j)) (i % 2^h)

def scatter (h C : ℕ) (T : List ℕ) (x : ℕ) :=
  ∑ i ∈ range C, lookup T (i*2^h + slice h i x)

theorem scatter_eq (f : ℕ → ℕ) (size : u < 2^n) (fit : n ≤ C*h) :
    scatter h C (scatterTable h C f) u = scan n f u := by
  refine Eq.trans ?_ (scan_tiled f u size fit)
  apply Finset.sum_congr rfl
  intro i hi
  have h₁ := slice_bound h i u
  have small : i*2^h + slice h i u < C*2^h :=
    (Nat.add_lt_add_left h₁ _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (Finset.mem_range.mp hi))
  rw [scatterTable,read_cell small,(unpair h₁).1,(unpair h₁).2]

end ThinMatmul.WordRAM
