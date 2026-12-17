import RamInstructions

/-! A product is an indexed read for every ordered pair of chunks and
two nested linear addition scans. Both inputs consist of one word.
No arithmetic operation on abstract ring elements is an instruction. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}

variable {X : Type} [AddCommGroup A] {l : List (Digit A)} {W : ℕ}
    {R : X → ROM} {x y : X → ℕ}


def productCost (C : ℕ) := 1+C*(1+C*(32+gateCost C+2)+gateCost C+2)

namespace Realizes
variable (room : Room h C W) (fit : lengthBits 1 l ≤ C*h)
    (read : ∀ a, R a 0 = correction h C l)
    (μ : X → A →+ A →+ A) (input : X → ℕ → ℕ → ℕ)
    (gen : ∀ a, Supply l (μ a) (input a)) (table : ∀ a, R a 3 = memory h C l (input a))

include room
def pairAddress (x y : X → ℕ) (bx : ∀ a, x a < W) (by' : ∀ a, y a < W)
    (i j : ℕ) (hi : i < C) (hj : j < C) :
    Realizes W R x y
      (fun z => index h C i j (slice h i (x z)) (slice h j (y z))) 30 := by
  have cap : C*C*2^h < W :=
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans_lt room.table
  have part (t : ℕ) (ht : t < C) : 2^(t*h) < W :=
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ ht.le)).trans_lt room.cap
  have top : (i*C+j)*2^h < W :=
    (Nat.mul_le_mul_right _ (pair_lt hi hj).le).trans_lt cap
  have small (z : X) : (i*C+j)*2^h + slice h i (x z) < C*C*2^h :=
    pair_lt (pair_lt hi hj) (slice_bound ..)
  have left : Realizes W R x y (fun z => (i*C+j)*2^h + slice h i (x z)) 7 :=
    bin .plus (lit _ top) (slice_at (left bx) bx room.unit (part _ hi)) (fun z => (small z).trans cap)
  have mid : Realizes W R x y (fun z => ((i*C+j)*2^h + slice h i (x z))*2^h) 9 :=
    bin .times left (lit _ room.unit)
      (fun z => (Nat.mul_le_mul_right _ (small z).le).trans_lt room.table)
  have out := bin .plus mid (slice_at (right by') by' room.unit (part _ hj))
    (fun z => (pair_lt (small z) (slice_bound ..)).trans room.table)
  exact out.le (by decide)

include fit gen table in
def readFragment (x y : X → A) (i j : ℕ) (hi : i < C) (hj : j < C) :
    Realizes W R (fun z => load 1 (x z) l) (fun z => load 1 (y z) l)
      (fun z => load 1 (μ z (decodePart l h i (slice h i (load 1 (x z) l)))
        (decodePart l h j (slice h j (load 1 (y z) l)))) l) 32 := by
  let a := alu h C l
  let v := fun z => load 1 (x z) l
  let w := fun z => load 1 (y z) l
  have ok (z : X) : lookup (R z 3) (index h C i j (slice h i (v z)) (slice h j (w z))) =
      load 1 (μ z (decodePart l h i (slice h i (v z))) (decodePart l h j (slice h j (w z)))) l := by
    rw [table]
    exact (readPair a _ hi hj (slice_bound ..) (slice_bound ..)).trans
      (cell_ok l fit (μ z) _ (codeBasis_ok l fit (μ z) (input z) (gen z)) i j _ _)
  have prog := pairAddress (R:=R) room v w (fun _ => (packed_lt fit _).trans room.cap)
    (fun _ => (packed_lt fit _).trans room.cap) i j hi hj
  have space : 3 < W := by have := room.tiny; omega
  exact (fetch 3 space prog (fun z => (ok z).trans_lt ((packed_lt fit _).trans room.cap))).eq ok

include fit read gen table in
def multiplyWords (valid : Valid l) (x y : X → A) :
    Realizes W R (fun z => load 1 (x z) l) (fun z => load 1 (y z) l)
      (fun z => load 1 (μ z (x z) (y z)) l) (productCost C) := by
  let f := fun (z : X) i => decodePart l h i (slice h i (load 1 (x z) l))
  let g := fun (z : X) j => decodePart l h j (slice h j (load 1 (y z) l))
  have part := fun i hi => addTotal (n:=C) (m:=32) (f:=fun z j => μ z (f z i) (g z j))
    room fit read (fun j hj => readFragment room fit μ input gen table x y i j hi hj)
  have all := addTotal (f:=fun z i => ∑ j ∈ range C, μ z (f z i) (g z j)) room fit read part
  apply all.eq
  intro z
  have a : ∑ i ∈ range C, f z i = x z := decodeAll l valid fit _
  have b : ∑ j ∈ range C, g z j = y z := decodeAll l valid fit _
  simp only [← map_sum,b]
  change load 1 (∑ i ∈ range C, flip (μ z) (y z) (f z i)) l = _
  rw [← map_sum,a];rfl

end Realizes
end ThinMatmul.WordRAM
