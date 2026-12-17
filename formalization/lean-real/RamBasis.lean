import RamEvaluate

/-! A certificate for every entry of the product table, uniform in the
supplied structure constants. The index of a generator comes from the
layout and the weight inside that coordinate comes from repeated doubling.
The code reads the input only at indices of the supplied square table. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}

variable {X : Type} [AddCommGroup A] {l : List (Digit A)} {W : ℕ}
    {R : X → ROM} {x y : X → ℕ}

def source (l : List (Digit A)) (φ : A →+ A →+ A) (i j : ℕ) :=
  load 0 (φ (generator l i) (generator l j)) l

def Presented (l : List (Digit A)) (φ : A →+ A →+ A) (T : List ℕ) :=
  ∀ i < l.length, ∀ j < l.length, lookup T (i*l.length+j) = source l φ i j

def basisCost (h C : ℕ) := 1+C*(3+9)+2*(C*h)*(gateCost C+7)
def buildCost (h C : ℕ) := 1+h*((1+h*(basisCost h C+8+gateCost C+2))+8+gateCost C+2)


theorem Room.basis {l : List (Digit A)} (b : Room h C W) (fit : lengthBits 1 l ≤ C*h) :
    l.length*l.length < W := by
  have e := ((len_bound l).1.trans (compact_bits l)).trans fit
  have bnd := e.trans (Nat.mul_le_mul_left C (Nat.lt_two_pow_self (n:=h)).le)
  refine (Nat.mul_le_mul bnd bnd).trans_lt ?_
  rw [show C*2^h*(C*2^h) = productSize h C from by unfold productSize;ring]
  exact b.table

namespace Realizes

variable (room : Room h C W) (fit : lengthBits 1 l ≤ C*h)
    (read : ∀ a, R a 0 = correction h C l)
    (pad : ∀ a, R a 1 = reformat 0 1 h C l)
    (μ : X → A →+ A →+ A) (given : ∀ a, Presented l (μ a) (R a 4))

include room fit read in
def double {f : X → A} (k : ℕ)
    (a : Realizes W R x y (fun z => load 1 (f z) l) m) :
    Realizes W R x y (fun z => load 1 (2^k • f z) l) (m+k*(gateCost C+7)) := by
  induction k with
  | zero => simpa using a
  | succ k ih =>
    have r : Realizes W R (fun z => load 1 (2^k • f z) l) (fun _ => 0)
        (fun z => load 1 (2^k • f z) l) 1 :=
      left (fun _ => (packed_lt fit _).trans room.cap)
    have expand := call ih (lit 0 (show 0 < W by have := room.tiny;omega))
      (addWord room fit read r r false)
    refine (expand.le (by rw [Nat.succ_mul];omega)).eq ?_
    intro z
    simp [pow_succ,mul_smul,two_smul,smul_add]

include room fit given in
def supplied (i j : ℕ) :
    Realizes W R x y (fun z => source l (μ z) i j) 3 := by
  by_cases ok : i < l.length ∧ j < l.length
  · have s := (pair_lt ok.1 ok.2).trans (room.basis fit)
    have room4 : 4 < W := by have := room.tiny;omega
    have off : Realizes W R x y (fun _ => i*l.length+j) 1 := lit _ s
    refine (fetch 4 room4 off ?_).eq (fun z => given z _ ok.1 _ ok.2)
    intro z
    rw [given z i ok.1 j ok.2]
    exact ((load_bound ..).trans_le
      (Nat.pow_le_pow_right (by decide) ((compact_bits l).trans fit))).trans room.cap
  · refine ((lit 0 (show 0 < W by have := room.tiny;omega) (r:=R) (x:=x) (y:=y)).le
      (by decide : 1 ≤ 3)).eq ?_
    intro z
    rcases not_and_or.mp ok with h|h <;> simp [source,generator,h]

include room fit read pad given in
def weights (i j : ℕ) (hi : i < C*h) (hj : j < C*h) :
    Realizes W R x y (fun z => load 1 (μ z (atom l i) (atom l j)) l) (basisCost h C) := by
  let p := slot l i
  let q := slot l j
  have src := supplied (x:=x) (y:=y) room fit μ given p.1 q.1
  have b : Realizes W R x y (fun z => load 1 (μ z (generator l p.1) (generator l q.1)) l)
      (1+C*(3+9)) :=
    transform room fit 0 1 1 (by have := room.tiny; omega) pad (compact_bits _) le_rfl src
  have all := double room fit read p.2 (double room fit read q.2 b)
  have cnt : 1+C*(3+9)+q.2*(gateCost C+7)+p.2*(gateCost C+7) ≤ basisCost h C := by
    have n : q.2+p.2 ≤ 2*(C*h) :=
      (Nat.add_le_add ((slot_bound l j).2.trans hj.le) ((slot_bound l i).2.trans hi.le)).trans
        (le_of_eq (two_mul _).symm)
    unfold basisCost
    rw [Nat.add_assoc,← Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ n) _
  refine (all.le cnt).eq ?_
  intro z
  have e : μ z (atom l i) (atom l j) =
      2^p.2 • μ z (generator l p.1) (atom l j) :=
    map_nsmul (flip (μ z) (atom l j)) _ (generator l p.1)
  rw [e]
  unfold atom
  rw [map_nsmul]

end Realizes
end ThinMatmul.WordRAM
