import RamGenerators

/-! Dense read-only products. First read the compact generator table.
Each binary table entry is then computed using just the addition unit,
bit tests and addresses. Every ordered pair of fragments has a fixed
place in one contiguous list. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}
variable [AddCommGroup A]


def sumWords (a : ALU) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => a.apply false (sumWords a f n) (f n)

def selectBits (a : ALU) (f : ℕ → ℕ) (x : ℕ) :=
  sumWords a (fun j => if x.testBit j then f j else 0) a.h

theorem sumWords_ok (l : List (Digit A)) (fit : lengthBits 1 l ≤ C*h)
    (f : ℕ → ℕ) (g : ℕ → A)
    (matchBits : ∀ i < n, f i = load 1 (g i) l) :
    sumWords (alu h C l) f n = load 1 (∑ j ∈ range n, g j) l := by
  induction n with
  | zero => simp [sumWords]
  | succ n ih =>
    rw [sumWords,ih (fun i hi => matchBits _ (by omega)),matchBits n (by omega),
      alu_ok _ fit,Finset.sum_range_succ]
    rfl

theorem selectBits_ok (l : List (Digit A)) (fit : lengthBits 1 l ≤ C*h)
    (f : ℕ → ℕ) (g : ℕ → A) (x : ℕ)
    (matchBits : ∀ i < h, f i = load 1 (g i) l) :
    selectBits (alu h C l) f x = load 1 (scan h g x) l := by
  apply sumWords_ok l fit
  intro i hi
  split <;> simp [matchBits i hi]

def cell (a : ALU) (base : ℕ → ℕ → ℕ) (i j x y : ℕ) :=
  selectBits a (fun r =>
    selectBits a (fun t => base (i*a.h+r) (j*a.h+t)) y) x

def flip (μ : A →+ A →+ A) (x : A) : A →+ A :=
  ⟨⟨fun y => μ y x,by simp⟩,by simp⟩

def productSize (h C : ℕ) := C*C*2^h*2^h

def productTable (a : ALU) (base : ℕ → ℕ → ℕ) :=
  tabulate (productSize a.h a.C) fun v =>
    let q := v/2^a.h
    let p := q/2^a.h
    cell a base (p/a.C) (p%a.C) (q%2^a.h) (v%2^a.h)

def index (h C i j x y : ℕ) := ((i*C+j)*2^h+x)*2^h+y

theorem pair_lt {i j : ℕ} (hi : i < n) (hj : j < m) : i*m+j < n*m :=
  (Nat.add_lt_add_left hj _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi)

theorem readPair (a : ALU) (base : ℕ → ℕ → ℕ) {i j x y : ℕ}
    (hi : i < a.C) (hj : j < a.C) (hx : x < 2^a.h) (hy : y < 2^a.h) :
    lookup (productTable a base) (index a.h a.C i j x y) = cell a base i j x y := by
  have small := pair_lt (pair_lt (pair_lt hi hj) hx) hy
  dsimp only [productTable,index,productSize]
  rw [read_cell small,(unpair hy).1,(unpair hy).2,(unpair hx).1,(unpair hx).2,
    (unpair hj).1,(unpair hj).2]

def multiply (a : ALU) (T : List ℕ) (x y : ℕ) :=
  sumWords a (fun i => sumWords a (fun j =>
    lookup T (index a.h a.C i j (slice a.h i x) (slice a.h j y))) a.C) a.C

variable (l : List (Digit A)) (fit : lengthBits 1 l ≤ C*h) (μ : A →+ A →+ A)
    (base : ℕ → ℕ → ℕ)
    (ok : ∀ j k, base j k = load 1 (μ (atom l j) (atom l k)) l)
include fit ok

theorem cell_ok (i j x y : ℕ) :
    cell (alu h C l) base i j x y =
    load 1 (μ (decodePart l h i x) (decodePart l h j y)) l := by
  let p := decodePart l h j y
  have e : μ (decodePart l h i x) p =
      scan h (fun r => μ (atom l (i*h+r)) p) x :=
    scan_map (flip μ p) x (fun r => atom l (i*h+r))
  rw [e]
  apply selectBits_ok _ fit
  intro r _
  unfold p decodePart
  rw [scan_map]
  apply selectBits_ok _ fit
  exact fun t _ => ok _ _

theorem product_ok (vl : Valid l) (x y : A) :
    multiply (alu h C l) (productTable (alu h C l) base) (load 1 x l) (load 1 y l) =
    load 1 (μ x y) l := by
  let a := alu h C l
  let f := fun i => decodePart l h i (slice h i (load 1 x l))
  let g := fun j => decodePart l h j (slice h j (load 1 y l))
  have e : μ x y = ∑ i ∈ range C, ∑ j ∈ range C, μ (f i) (g j) := by
    calc
      μ x y = flip μ y (∑ i ∈ range C, f i) := by
        rw [show ∑ i ∈ range C, f i = x from decodeAll l vl fit x]; rfl
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [← map_sum,show ∑ j ∈ range C, g j = y from decodeAll l vl fit y];rfl
  rw [e]
  apply sumWords_ok _ fit
  intro i hi
  apply sumWords_ok _ fit
  intro j hj
  exact (readPair a base hi hj (slice_bound h _ _) (slice_bound h _ _)).trans
    (cell_ok l fit μ base ok i j _ _)

omit fit ok in
def memory (h C : ℕ) (l : List (Digit A)) (input : ℕ → ℕ → ℕ) :=
  let a := alu h C l
  productTable a (codeBasis a (reformat 0 1 h C l) (slot l) input)

omit ok in
theorem gate_ok (vl : Valid l) (input : ℕ → ℕ → ℕ) (supply : Supply l μ input) (x y : A) :
    multiply (alu h C l) (memory h C l input) (load 1 x l) (load 1 y l) =
    load 1 (μ x y) l :=
  product_ok l fit μ _ (codeBasis_ok l fit μ input supply) vl x y

end ThinMatmul.WordRAM
