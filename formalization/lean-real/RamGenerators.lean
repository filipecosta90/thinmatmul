import RamGuard

/-! Generator products are supplied in compact format. A set bit in
a coordinate represents the corresponding generator multiplied by
a power of two. Padding bits and out-of-range positions have value zero. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}
variable [AddCommGroup A]


def Valid (l : List (Digit A)) : Prop :=
  ∀ x, (l.map (fun a => a.val x • a.base)).sum = x

def slot : List (Digit A) → ℕ → ℕ × ℕ
  | [],_ => (0,0)
  | a::l,i => if i < Digit.span 1 a then (0,i) else
      let e := slot l (i-Digit.span 1 a)
      (e.1+1,e.2)

def generator (l : List (Digit A)) (i : ℕ) : A :=
  (l[i]?.map Digit.base).getD 0

def atom (l : List (Digit A)) (i : ℕ) : A :=
  2^(slot l i).2 • generator l (slot l i).1

theorem slot_bound (l : List (Digit A)) (i : ℕ) :
    (slot l i).1 ≤ l.length ∧ (slot l i).2 ≤ i := by
  induction l generalizing i with
  | nil => simp [slot]
  | cons a l ih =>
    rw [slot,List.length_cons]
    split
    · simp
    have := ih (i-Digit.span 1 a)
    dsimp;omega

theorem read_atom (l : List (Digit A)) (x : A) :
    scan (lengthBits 1 l) (atom l) (load 1 x l) =
    (l.map (fun a => a.val x • a.base)).sum := by
  induction l with
  | nil => simp [scan]
  | cons a l ih =>
    rw [len_cons,load,scan_split _ _ (a.value_bound 1 x),List.map_cons,List.sum_cons,← ih]
    congr 1
    · have first : scan (Digit.span 1 a) (atom (a::l)) (a.val x) =
          scan (Digit.span 1 a) (fun j => 2^j • a.base) (a.val x) :=
        scan_congr _ (fun j hj => by simp [atom,slot,hj,generator])
      rw [first,scan_sum]
      have g := PackedRam.digit_read a.base (a.val x) (Digit.span 1 a)
      rw [Nat.mod_eq_of_lt (a.value_bound 1 x)] at g
      simpa only [PackedRam.digitWeight,natCast_zsmul] using g
    · apply scan_congr
      intro i _
      simp [atom,slot,Nat.not_lt.mpr (Nat.le_add_right _ _),generator]

def decodePart (l : List (Digit A)) (h i x : ℕ) :=
  scan h (fun j => atom l (i*h+j)) x

theorem decodeAll (l : List (Digit A)) (vl : Valid l) (fit : lengthBits 1 l ≤ C*h) (x : A) :
    ∑ i ∈ range C, decodePart l h i (slice h i (load 1 x l)) = x :=
  (scan_tiled _ _ (load_bound ..) fit).trans ((read_atom l x).trans (vl x))

def repeatAdd (a : ALU) (v : ℕ) : ℕ → ℕ
  | 0 => v
  | k+1 =>
    let w := repeatAdd a v k
    a.apply false w w

theorem repeatAdd_ok (l : List (Digit A)) (fit : lengthBits 1 l ≤ C*h) (x : A) (k : ℕ) :
    repeatAdd (alu h C l) (load 1 x l) k = load 1 (2^k • x) l := by
  induction k with
  | zero => simp [repeatAdd]
  | succ k ih =>
    rw [repeatAdd,ih,alu_ok _ fit]
    simp [pow_succ, mul_smul, two_smul,smul_add]

def codeBasis (a : ALU) (padding : List ℕ) (atBit : ℕ → ℕ × ℕ)
    (input : ℕ → ℕ → ℕ) (j k : ℕ) :=
  let p := atBit j
  let q := atBit k
  let r := scatter a.h a.C padding (input p.1 q.1)
  repeatAdd a (repeatAdd a r q.2) p.2

def Supply (l : List (Digit A)) (μ : A →+ A →+ A) (input : ℕ → ℕ → ℕ) : Prop :=
  ∀ i j, input i j = load 0 (μ (generator l i) (generator l j)) l

theorem supply_from_list (l : List (Digit A)) (μ : A →+ A →+ A) (input : List ℕ)
    (ok : ∀ i < l.length, ∀ j < l.length,
      lookup input (i*l.length+j) = load 0 (μ (generator l i) (generator l j)) l) :
    Supply l μ (fun i j => if i < l.length ∧ j < l.length then lookup input (i*l.length+j) else 0) := by
  intro i j
  by_cases hi : i < l.length
  · by_cases hj : j < l.length
    · exact (ite_eq_left ⟨hi,hj⟩).trans (ok i hi j hj)
    · simp [hj,generator]
  · simp [hi,generator]

theorem compact_bits (l : List (Digit A)) : lengthBits 0 l ≤ lengthBits 1 l := by
  induction l with
  | nil => simp
  | cons a l ih => rw [len_cons,len_cons];unfold Digit.span;omega

theorem codeBasis_ok (l : List (Digit A)) (fit : lengthBits 1 l ≤ C*h)
    (μ : A →+ A →+ A) (input : ℕ → ℕ → ℕ) (supply : Supply l μ input)
    (j k : ℕ) :
    codeBasis (alu h C l) (reformat 0 1 h C l) (slot l) input j k =
    load 1 (μ (atom l j) (atom l k)) l := by
  have cap : lengthBits 0 l ≤ C*h := (compact_bits l).trans fit
  dsimp only [codeBasis]
  rw [show (alu h C l).h = h from rfl,show (alu h C l).C = C from rfl]
  rw [supply,convert 0 1 _ _ cap]
  rw [repeatAdd_ok l fit,repeatAdd_ok l fit]
  let z := atom l k
  let f : A →+ A := ⟨⟨fun x => μ x z,by simp⟩,by simp⟩
  have g : μ (atom l j) z = 2^(slot l j).2 • μ (generator l (slot l j).1) z :=
    map_nsmul f (2^(slot l j).2) (generator l (slot l j).1)
  rw [g]
  unfold z
  simp only [atom,map_nsmul]

end ThinMatmul.WordRAM
