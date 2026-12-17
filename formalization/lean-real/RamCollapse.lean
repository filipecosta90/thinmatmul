import RamRoot
import RamSerialize

/-! Summing lanes on the same arithmetic chip. Each compact operand
is placed in the low lane and extended by zeroes before addition. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}
variable [AddCommGroup A]
variable {g : ℕ}

open Straight
variable {I J O : Type} {a b c W : ℕ} {l : List (Digit A)} {p : Chip C}
open scoped Classical
noncomputable section

open PackedRam (rowOrder adjacent left matrix)
open Copies (major minor combine join_split)
variable {d e f : ℕ}

namespace Last


def foldWord (p : Chip C) (W : ℕ) (R : ROM) (s : ℕ) (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (p.add false).eval W R (foldWord p W R s w i) (p.pad.eval W R (slice s i w) 0)

def collapse (p : Chip C) (W : ℕ) (R : ROM) (s g : ℕ) (w : ℕ) :=
  p.remove.eval W R (foldWord p W R s (p.remove.eval W R w 0) g) 0

theorem lane_slice (x : Fin g → A) (i : Fin g) :
    slice (lengthBits 0 l) i.val (load 0 x (layout l g)) = load 0 (x i) l := by
  let s := lengthBits 0 l
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < s
  · rw [slice_bits _ _ hj,load_layout]
    exact strands_bit _ (fun _ => load_bound ..) i hj
  have sz : 2^s ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) (not_lt.mp hj)
  rw [Nat.testBit_lt_two_pow ((slice_bound ..).trans_le sz),
      Nat.testBit_lt_two_pow ((load_bound ..).trans_le sz)]

def low (hg : 0 < g) (a : A) : Fin g → A := Pi.single (⟨0,hg⟩ : Fin g) a

theorem low_code (hg : 0 < g) (l : List (Digit A)) (a : A) :
    load 0 (low hg a) (layout l g) = load 0 a l := by simp [low,load_only]

theorem low_add (hg : 0 < g) (x y : A) : low hg (x+y) = low hg x + low hg y := by
  funext i
  by_cases hi : i = ⟨0,hg⟩ <;> simp [low,hi]

theorem foldWord_ok (hg : 0 < g)
    (D : Instance (layout l g)) (good : p.Correct W h (layout l g))
    (x : Fin g → A) (n : ℕ) (hn : n ≤ g) :
    foldWord p W (p.init.setup W h D.input) (lengthBits 0 l) (load 0 x (layout l g)) n =
      load 1 (low hg (∑ i ∈ range n, if hi : i < g then x ⟨i,hi⟩ else 0)) (layout l g) := by
  induction n with
  | zero => simp [foldWord,low]
  | succ i ih =>
    have hi : i < g := hn
    rw [foldWord,ih hi.le,lane_slice x (⟨_,hi⟩ : Fin g),← low_code hg l (x ⟨_,hi⟩),
      (good D).1,(good D).2.2.1,Finset.sum_range_succ,dite_eq_left hi,low_add]
    rfl

theorem collapse_ok (hg : 0 < g)
    (D : Instance (layout l g)) (good : p.Correct W h (layout l g))
    (x : Fin g → A) :
    collapse p W (p.init.setup W h D.input) (lengthBits 0 l) g
      (load 1 x (layout l g)) = load 0 (∑ i, x i) l := by
  rw [collapse,(good D).2.1,foldWord_ok hg D good x g le_rfl,(good D).2.1,low_code,
    ← Fin.sum_univ_eq_sum_range]
  simp

def gather (g : ℕ) (y : Grid e f → A) (o : Grid (blocks e g) f) (k : Fin g) :=
  if h : o.1.val*g+k.val < e then y (⟨_,h⟩,o.2) else 0

def collect (s g e f : ℕ) (Y : List ℕ) :=
  rowOrder fun o : Grid (blocks e g) f =>
    strands s (List.ofFn fun k : Fin g => if o.1.val*g+k.val < e then
      grab Y f (o.1.val*g+k.val) o.2.val else 0)

theorem collect_ok (l : List (Digit A)) (g : ℕ) (y : Grid e f → A) :
    collect (lengthBits 0 l) g e f (compact l y) = compact (layout l g) (gather g y) := by
  apply congrArg rowOrder
  funext o
  rw [load_layout]
  apply congrArg (strands _)
  apply congrArg List.ofFn
  funext k
  unfold gather
  split
  · next hit => exact compact_at l y ⟨_,hit⟩ o.2
  · simp

def flattenOutput (s g n : ℕ) (Z : List ℕ) :=
  tabulate (blocks n g) fun i => strands s
    (List.ofFn fun k : Fin g => lookup Z (i*g+k.val))

theorem flatten_correct (l : List (Digit A)) (g : ℕ) (x : Grid d f → A) :
    flattenOutput (lengthBits 0 l) g (d*f) (compact l x) = binary l g x := rfl

end Last
end
end ThinMatmul.WordRAM
