import RamBasis
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}

variable {X : Type} [AddCommGroup A] {l : List (Digit A)} {W : ℕ}
    {R : X → ROM} {x y : X → ℕ}


namespace Realizes

variable (room : Room h C W)

include room in
def chosen {f d : X → ℕ}
    (bit : Realizes W R x y d 1) (bound : ∀ z, d z < W)
    (hi : n < h) (code : Realizes W R x y f m) (small : ∀ z, f z < W) :
    Realizes W R x y (fun z => if (d z).testBit n then f z else 0) (m+8) := by
  have r : 2^n < W := (Nat.pow_le_pow_right (by decide) hi.le).trans_lt room.unit
  have j : 2 < W := by have := room.tiny;omega
  have u := bin .quot bit (lit _ r) (fun z => (Nat.div_le_self ..).trans_lt (bound z))
  have v := bin .rem u (lit _ j) (fun z => (Nat.mod_lt _ (by decide : 0 < 2)).trans j)
  have eq (z : X) : f z*((d z)/2^n%2) = if (d z).testBit n then f z else 0 := by
    have := Nat.mod_lt (d z/2^n) (by decide : 0 < 2)
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases (show d z/2^n%2 = 0 ∨ d z/2^n%2 = 1 by omega) with a|a <;> simp [a]
  have cap (z : X) : f z*((d z)/2^n%2) < W := by
    rw [eq];split;exact small z;exact (Nat.zero_le _).trans_lt (small z)
  exact ((bin .times code v cap).le (by omega)).eq eq

variable (fit : lengthBits 1 l ≤ C*h)
    (read : ∀ a, R a 0 = correction h C l)
    (pad : ∀ a, R a 1 = reformat 0 1 h C l)
    (μ : X → A →+ A →+ A) (given : ∀ a, Presented l (μ a) (R a 4))

include room fit read in
def bits {f : X → ℕ → A} {d : X → ℕ} (bit : Realizes W R x y d 1)
    (bound : ∀ z, d z < W) (basis : ∀ i < h, Realizes W R x y (fun z => load 1 (f z i) l) m) :
    Realizes W R x y (fun z => load 1 (scan h (f z) (d z)) l) (1+h*(m+8+gateCost C+2)) := by
  apply addTotal (m:=m+8) room fit read
  intro i hi
  refine (chosen room bit bound hi (basis _ hi) (fun _ => (packed_lt fit _).trans room.cap)).eq ?_
  intro z
  split <;> simp only [load_zero]

include room fit read pad given in
def productCells (i j : ℕ) (hi : i < C) (hj : j < C)
    (a : ∀ z, x z < 2^h) (b : ∀ z, y z < 2^h) :
    Realizes W R x y (fun z => load 1
      (μ z (decodePart l h i (x z)) (decodePart l h j (y z))) l) (buildCost h C) := by
  let term := fun z r t => μ z (atom l (i*h+r)) (atom l (j*h+t))
  have bx : ∀ z, x z < W := fun z => (a z).trans room.unit
  have by' : ∀ z, y z < W := fun z => (b z).trans room.unit
  have part := fun r hr => bits (f:=fun z => term z r) (x:=x) room fit read (right by') by'
    (fun t ht => weights room fit read pad μ given _ _ (pair_lt hi hr) (pair_lt hj ht))
  have prog := bits (f:=fun z r => scan h (term z r) (y z)) room fit read (left bx) bx part
  apply prog.eq
  intro z
  have eq := scan_map (s:=h) (flip (μ z) (decodePart l h j (y z))) (x z)
    (fun r => atom l (i*h+r))
  refine congrArg (fun v => load 1 v l) (Eq.trans ?_ eq.symm)
  exact scan_congr _ (fun i _ => (scan_map _ _ _).symm)

end Realizes

/-- The directory contains only the three unary tables and supplied data.
In particular the product table is absent while these codes run. -/
def initialROM (l : List (Digit A)) (h C : ℕ) (supply : List ℕ) : ROM
  | 0 => correction h C l
  | 1 => reformat 0 1 h C l
  | 2 => reformat 1 0 h C l
  | 4 => supply
  | _ => []

def finalROM (l : List (Digit A)) (h C : ℕ) (supply table : List ℕ) : ROM :=
  fun i => if i = 3 then table else initialROM l h C supply i

structure Instance (l : List (Digit A)) where
  op : A →+ A →+ A
  input : List ℕ
  ok : Presented l op input

abbrev PairInputs (l : List (Digit A)) (h : ℕ) :=
  Instance l × Fin (2^h) × Fin (2^h)

def cell_program (room : Room h C W) (fit : lengthBits 1 l ≤ C*h)
    (i j : ℕ) (hi : i < C) (hj : j < C) :
    {p : Code // p.cost ≤ buildCost h C ∧ ∀ D : Instance l, ∀ x < 2^h, ∀ y < 2^h,
      p.eval W (initialROM l h C D.input) x y =
        lookup (memory h C l (source l D.op)) (index h C i j x y)} := by
  let T := PairInputs l h
  let r := fun z : T => initialROM l h C z.1.input
  obtain ⟨p,cap,eq⟩ := Realizes.productCells (R:=r) (x:=fun z => z.2.1.val)
    (y:=fun z => z.2.2.val) room fit (fun _ => rfl) (fun _ => rfl)
    (fun z => z.1.op) (fun z => z.1.ok) i j hi hj (fun z => z.2.1.isLt) (fun z => z.2.2.isLt)
  refine ⟨p,cap,?_⟩
  intro D x hx y hy
  refine (eq (D,⟨x,hx⟩,⟨y,hy⟩)).trans ?_
  exact ((readPair (alu h C l) _ hi hj hx hy).trans
    (cell_ok l fit D.op _ (codeBasis_ok l fit D.op (source l D.op) (fun _ _ => rfl)) i j x y)).symm

end ThinMatmul.WordRAM
