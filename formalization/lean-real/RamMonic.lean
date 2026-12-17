import RamRoot

/-! Canonical representatives modulo a monic polynomial. The input
contains the r lower coefficients in increasing degree. Each row of
the growing array is one residue x^i. The first r rows are the identity.
Subsequent rows are computed by the supplied monic recurrence, keeping
each accumulator reduced modulo p. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Straight (Grid MM)
namespace Monic
variable {p r n s g h C a b c : ℕ}

abbrev V (p r : ℕ) := Fin r → ZMod p


def data (hp : 2 ≤ p) : List (Digit (ZMod p)) :=
  [⟨p,hp,AddMonoidHom.id _,1⟩]

theorem data_valid (hp : 2 ≤ p) : Valid (data hp) := by
  let : NeZero p := ⟨by omega⟩
  intro x
  simp [data,Digit.val,nsmul_eq_mul]

def digits (hp : 2 ≤ p) (r : ℕ) := layout (data hp) r

theorem digits_valid (hp : 2 ≤ p) (r : ℕ) : Valid (digits hp r) :=
  layout_valid _ _ (data_valid hp)

theorem digits_len (hp : 2 ≤ p) (r : ℕ) : (digits hp r).length = r := by
  simp [digits,length_layout,data]

theorem digits_bits (hp : 2 ≤ p) (r : ℕ) : lengthBits 0 (digits hp r) = r*width p := by
  simp [digits,bits_layout,data,Digit.span]

theorem digits_base (hp : 2 ≤ p) (i : Fin r) :
    generator (digits hp r) i.val = Pi.single i 1 := by
  have h := generators (data hp) i 0 (by simp [data])
  simpa [digits,data,generator] using h

theorem digits_load (hp : 2 ≤ p) (x : V p r) :
    load 0 x (digits hp r) = strands (width p) (List.ofFn fun i => (x i).val) := by
  rw [digits,load_layout]
  simp [data,Digit.span,Digit.val,load]

def unitRows (r : ℕ) : Array2 :=
  (List.range r).map fun i => tabulate r (fun j => if j=i then 1 else 0)

def coord (B : Array2) (i j : ℕ) := lookup (fetchRow 0 B i) j

def partialSum (p : ℕ) (Q : List ℕ) (B : Array2) (k j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (partialSum p Q B k j i + lookup Q i * coord B (k+i) j)%p

def next (p r : ℕ) (Q : List ℕ) (B : Array2) (k : ℕ) :=
  tabulate r fun j => (p-partialSum p Q B k j r)%p

def powers (p r : ℕ) (Q : List ℕ) : ℕ → Array2
  | 0 => unitRows r
  | k+1 => let B := powers p r Q k
    B ++ [next p r Q B k]

def coefs (p r : ℕ) (Q : List ℕ) : V p r := fun j => (lookup Q j.val : ZMod p)

def vector (p r : ℕ) (B : Array2) (i : ℕ) : V p r :=
  fun j => (coord B i j.val : ZMod p)

theorem powers_length (Q : List ℕ) : (powers p r Q n).length = r+n := by
  induction n with
  | zero => simp [powers,unitRows]
  | succ n ih => simp [powers,ih,add_assoc]

theorem initial_row (i : Fin r) : vector p r (unitRows r) i.val = Pi.single i 1 := by
  funext j
  simp only [vector,coord,fetchRow,unitRows,List.getElem?_map,List.getElem?_range i.isLt,
    Option.map_some,Option.getD_some,read_cell j.isLt,Pi.single_apply]
  simp [Fin.ext_iff]

theorem partial_reduced (hp : 0 < p) (Q : List ℕ) (B : Array2) (k j i : ℕ) :
    partialSum p Q B k j i < p := by
  cases i with
  | zero => exact hp
  | succ _ => exact Nat.mod_lt _ hp

theorem partial_mod (p : ℕ) (Q : List ℕ) (B : Array2) (k j i : ℕ) :
    (partialSum p Q B k j i : ZMod p) =
      ∑ z ∈ Finset.range i, (lookup Q z : ZMod p)*coord B (k+z) j := by
  induction i with
  | zero => simp [partialSum]
  | succ i ih =>
    rw [partialSum,ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,ih,Finset.sum_range_succ]

theorem next_formula (hp : 0 < p) (Q : List ℕ) (B : Array2) (k : ℕ) (j : Fin r) :
    (lookup (next p r Q B k) j.val : ZMod p) =
      -(∑ i : Fin r, coefs p r Q i * vector p r B (k+i.val) j) := by
  rw [next,read_cell j.isLt,ZMod.natCast_mod,Nat.cast_sub (partial_reduced hp ..).le,
    ZMod.natCast_self,zero_sub,partial_mod]
  exact congrArg Neg.neg (Fin.sum_univ_eq_sum_range
    (fun z => (lookup Q z : ZMod p)*coord B (k+z) j.val) r).symm

theorem powers_last (hp : 0 < p) (Q : List ℕ) (k : ℕ) (j : Fin r) :
    vector p r (powers p r Q (k+1)) (r+k) j =
      -(∑ i : Fin r, coefs p r Q i * vector p r (powers p r Q k) (k+i.val) j) := by
  unfold vector coord fetchRow
  rw [powers]
  rw [List.getElem?_append_right (by rw [powers_length]),powers_length,Nat.sub_self]
  exact next_formula hp Q _ k j

theorem powers_old (Q : List ℕ) {k i : ℕ} (hi : i < r+k) :
    vector p r (powers p r Q (k+1)) i = vector p r (powers p r Q k) i := by
  funext j
  unfold vector coord fetchRow
  rw [powers]
  rw [List.getElem?_append_left (by rw [powers_length]; exact hi)]

end Monic
end ThinMatmul.WordRAM
