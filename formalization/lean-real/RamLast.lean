import RamContraction
/-! Finite cost of the packed input variant. The contraction axis
is grouped before execution. At most m*g ≤ ceil(N/g) scalar gathers
and lane additions per row are charged outside the amplified circuit. -/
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

open PackedRam (RoundedRoot)

def moves (n m g : ℕ) := n*blocks n g + n*m + blocks n g*m*g + n*m*g + blocks (n*m) g*g

theorem moves_bound (hg : 0 < g) (soon : m*g*g ≤ n) :
    moves n m g ≤ 5*(n*blocks n g) := by
  have le : m*g ≤ blocks n g :=
    Nat.le_of_mul_le_mul_right (soon.trans (blocks_bounds n hg).1) hg
  have all (v : ℕ) : blocks v g ≤ v := blocks_min hg (Nat.le_mul_of_pos_right _ hg)
  have u := Nat.mul_le_mul_left n ((Nat.le_mul_of_pos_right m hg).trans le)
  have v : n*m*g ≤ n*blocks n g := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ le
  have t := (Nat.mul_le_mul_right g (all (n*m))).trans v
  have z := (Nat.mul_le_mul_right g (Nat.mul_le_mul_right m (all n))).trans v
  unfold moves
  omega

def clock (F : Program) (u : Chip C) (h g s a b c t n m : ℕ) :=
  F.elapsed u h g s a c b t + u.slot*moves n m g

def rateLast (t C D Z : ℕ) :=
  (rootRate t C D Z + (128+5*unitCost (2*C))*5)*4

theorem area_swap (a b c : ℕ) : area a c b = area a b c := by
  unfold area
  rw [mul_comm c b]
  omega

theorem elapsed_swap (F : Program) (u : Chip C) (h g s a b c t : ℕ) :
    F.elapsed u h g s a c b t = F.elapsed u h g s a b c t := by
  have same : F.ticks a c b t = F.ticks a b c t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Program.ticks,Program.ticks,ih,area_swap (a^t) (b^t) (c^t),Program.width,
        area_swap a b c]
      rfl
  rw [Program.elapsed,Program.elapsed,same,area_swap (a^t) (b^t) (c^t)]

def Runs (l : List (Digit A)) (F : Program) (C h a b c t n m z k : ℕ) : Prop :=
  let g := lanes h (lengthBits 0 l)
  F.Fits a c b ∧ ∀ W, capacity h C ≤ W → ∃ u : Chip (2*C),
    u.Small h ∧ z + clock F u h g l.length a b c t n m ≤ k ∧
    ∀ (D : Instance l) (x : Grid n n → A) (y : Grid n m → A),
      productPlan F u W h g l.length (lengthBits 0 l) a b c t n n m
        D.input (binary l g x) (binary l g y) =
      binary l g (matrix (bi D.op) x y)

theorem from_factor {D Z z : ℕ} (hh : 0 < h) (budget : 2^(16*h) ≤ n*n)
    (long : h ≤ n) (few : m*h*h ≤ n)
    (hs : 0 < lengthBits 0 l) (size : lengthBits 0 l ≤ C*h) (ok : Valid l)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (rows : RoundedRoot n t a)
    (inner : RoundedRoot (blocks n (lanes h (lengthBits 0 l))) t c) (cols : m ≤ b^t)
    (Q : MM a c b) (valid : Q.Correct) (side : area a b c ≤ D*(a*c))
    (work : Q.work ≤ D*(a*c)) (initial : z ≤ Z*(a*c)^t) :
    Runs l (machine Q) C h a b c t n m z
      (rateLast t C D Z*blocks (n*n*lengthBits 0 l) h) := by
  let g := lanes h (lengthBits 0 l)
  have hg := PackedRam.lanes_pos h (lengthBits 0 l)
  have big : 0 < C := Nat.pos_of_mul_pos_right (hs.trans_le size)
  have fit : lengthBits 1 (layout l g) ≤ 2*C*h := by
    refine (len_bound _).2.trans ?_
    rw [bits_layout,mul_assoc 2 C]
    exact Nat.mul_le_mul_left _ (lane_bits hs size).2
  refine ⟨machine_fits Q,fun W hw => ?_⟩
  have room : Room h (2*C) W :=
    room_of_capacity hh (by omega) (by rw [← mul_assoc];exact hw)
  let u := (image room fit (layout_valid l g ok)).chip
  obtain ⟨fast,correct⟩ := image_ok room fit (layout_valid l g ok)
  refine ⟨u,fast,?_,fun D x y => contraction_correct D correct hs hg ha hb Q valid
    t rows.1 inner.1 cols x y⟩
  have width : (machine Q).width a b c ≤ D*(a*c) := by
    rw [Program.width,machine,work_lower]
    exact max_le work side
  have le : g ≤ h := small_groups hh _
  have excess := moves_bound hg ((Nat.mul_le_mul (Nat.mul_le_mul_left m le) le).trans few)
  have groups := PackedRam.total_groups n hh hs size (long.trans (Nat.le_mul_of_pos_right n hs))
  rw [clock,elapsed_swap,← add_assoc,rateLast,mul_assoc _ 4]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ groups)
  rw [add_mul,mul_assoc (128+_)]
  exact Nat.add_le_add (raised_time hh budget hs size ha hc rows inner fast width initial le_rfl)
    (Nat.mul_le_mul (chip_slot fast) excess)

end Last
end
end ThinMatmul.WordRAM
