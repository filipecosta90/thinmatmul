import RamRoom

/-! Instruction counts for the correction table and for successive
additions along a row. Registers zero, one and two of the table
directory refer to the correction and the two layout tables. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}

variable {X : Type} [AddCommGroup A] {l : List (Digit A)} {W : ℕ}
    {R : X → ROM} {x y : X → ℕ}


def gateCost (C : ℕ) := 40*(C+1)

namespace Realizes
variable (room : Room h C W) (fit : lengthBits 1 l ≤ C*h)
    (read : ∀ a, R a 0 = correction h C l)
include room fit read

def raw_alu (sub : Bool) (u v : X → ℕ) (hu : ∀ a, u a < 2^(C*h))
    (hv : ∀ a, v a < 2^(C*h)) :
    Realizes W R u v (fun a => (alu h C l).apply sub (u a) (v a)) (gateCost C) := by
  let b := 2^(C*h)
  let p := package 1 Digit.m l
  let t := package 1 offset l
  have cap := room.digits
  have bp : p < b := (constants_lt fit).1
  have bt : t < b := (constants_lt fit).2
  have left : Realizes W R u v u 1 := left (fun a => (hu a).trans room.cap)
  have right : Realizes W R u v v 1 := right (fun a => (hv a).trans room.cap)
  let g := fun a => if sub then p - v a else v a
  have sm (a : X) : g a < b := by unfold g;split;exact (Nat.sub_le ..).trans_lt bp;exact hv a
  have z : Realizes W R u v g 3 := by
    cases sub
    · exact right.le (by decide)
    · exact bin .minus (lit p (bp.trans room.cap)) right
        (fun _ => (Nat.sub_le ..).trans_lt (bp.trans room.cap))
  let f := fun a => u a + g a
  have sh (a : X) : f a < W := by unfold f;have := sm a;have := hu a;unfold b at *;omega
  have flow : Realizes W R u v f 5 := bin .plus left z sh
  have plus (a : X) : f a + t < W := by
    unfold f
    have := sm a
    have := hu a
    unfold b at *
    omega
  have high : Realizes W R u v (fun a => f a + t) 7 :=
    bin .plus flow (lit t (bt.trans room.cap)) plus
  have g' := scatter_at _ (show 0 < W by have := room.tiny;omega) read high plus room.unit
    room.cap room.short (fun a => (scatter_mask fit (f a + t)).trans room.cap)
  have done := bin .minus flow g' (fun a => (Nat.sub_le ..).trans_lt (sh a))
  exact done.le (by unfold gateCost;omega)

def addWord {f g : X → A}
    (a : Realizes W R x y (fun z => load 1 (f z) l) n)
    (b : Realizes W R x y (fun z => load 1 (g z) l) m) (sub : Bool) :
    Realizes W R x y (fun z => load 1 (if sub then f z - g z else f z + g z) l)
      (n+m+gateCost C+2) := by
  have body := raw_alu room fit read sub (fun z => load 1 (f z) l) (fun z => load 1 (g z) l)
    (fun _ => packed_lt fit _) (fun _ => packed_lt fit _)
  exact (call a b body).eq (fun _ => alu_ok _ fit ..)

def addTotal {f : X → ℕ → A}
    (terms : ∀ i < n, Realizes W R x y (fun z => load 1 (f z i) l) m) :
    Realizes W R x y (fun z => load 1 (∑ i ∈ range n, f z i) l) (1+n*(m+gateCost C+2)) := by
  induction n with
  | zero =>
    simpa using lit 0 (show 0 < W by have := room.tiny; omega) (r:=R) (x:=x) (y:=y)
  | succ n ih =>
    have a := ih (fun i h => terms i (by omega))
    have f := addWord room fit read a (terms n (by omega)) false
    simp only [Finset.sum_range_succ,Nat.succ_mul]
    exact f.le (by omega)

omit read in
def transform (p q : ℕ) (table : ℕ) (idx : table < W)
    (get : ∀ a, R a table = reformat p q h C l)
    (lo : lengthBits p l ≤ lengthBits 1 l) (hi : lengthBits q l ≤ lengthBits 1 l)
    {f : X → A} (src : Realizes W R x y (fun z => load p (f z) l) n) :
    Realizes W R x y (fun z => load q (f z) l) (1+C*(n+9)) := by
  have cap (p : ℕ) (eq : lengthBits p l ≤ lengthBits 1 l) (a : A) : load p a l < W :=
    ((load_bound ..).trans_le (Nat.pow_le_pow_right (by decide) (eq.trans fit))).trans room.cap
  refine (scatter_at _ idx get src (fun z => cap _ lo (f z)) room.unit room.cap room.short ?_).eq
    (fun _ => convert p q _ _ (lo.trans fit))
  intro z
  rw [convert p q _ _ (lo.trans fit)]
  exact cap _ hi _

end Realizes
end ThinMatmul.WordRAM
