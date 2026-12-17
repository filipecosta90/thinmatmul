import RamAmplify

/-! Quantitative amplification in the presence of an initial setup
charge. A polynomial in the root area is absorbed by taking a fixed
power at least its degree. The bound applies to any such initial charge
and makes no assumption on how to generate an efficient root template. -/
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

open PackedRam (RoundedRoot)

def Program.elapsed (F : Program) (p : Chip C) (h g d₀ a b c t : ℕ) :=
  p.init.time h + 128 * (g + (g*d₀)*(g*d₀)) +
    p.slot * (F.ticks a b c t + 10 * area (a^t) (b^t) (c^t))

def rootRate (t C D Z : ℕ) :=
  Z*4^t + (early (2*C) + 128*(1+C*C)) +
    (128+5*unitCost (2*C)) * ((11+10*t)*(4*D)^t)

theorem rounded_area (rows : RoundedRoot d t a) (cols : RoundedRoot f t c) {D : ℕ}
    (size : n ≤ D*(a*c)) : n^t ≤ (4*D)^t*(d*f) := by
  apply Nat.le_trans (Nat.pow_le_pow_left size t)
  rw [mul_pow,mul_pow a]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (PackedRam.root_bound rows)
    (PackedRam.root_bound cols))) ?_
  rw [show 4*D = 2*2*D by rfl,mul_pow,mul_pow]
  exact le_of_eq (by ac_rfl)

theorem raised_time {D Z z r : ℕ} {F : Program} {u : Chip (2*C)}
    (hh : 0 < h) (budget : 2^(16*h) ≤ d*f)
    (hs : 0 < lengthBits 0 l) (size : lengthBits 0 l ≤ C*h)
    (ha : 0 < a) (hc : 0 < c)
    (rows : RoundedRoot d t a) (cols : RoundedRoot (blocks f (lanes h (lengthBits 0 l))) t c)
    (fast : u.Small h) (le : F.width a b c ≤ D*(a*c))
    (initial : z ≤ Z*(a*c)^r) (power : r ≤ t) :
    z + F.elapsed u h (lanes h (lengthBits 0 l)) l.length a b c t ≤
      rootRate t C D Z * (d*blocks f (lanes h (lengthBits 0 l))) := by
  let L := d*blocks f (lanes h (lengthBits 0 l))
  have init : z ≤ Z*4^t*L := by
    have high : (a*c)^t ≤ 4^t*L := by
      simpa [L] using rounded_area rows cols (D:=1) (n:=a*c) (by simp)
    rw [mul_assoc]
    exact initial.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right
      (Nat.mul_pos ha hc) power).trans high))
  have copies : F.ticks a b c t + 10 * area (a^t) (b^t) (c^t) ≤
      ((11+10*t)*(4*D)^t)*L := by
    have up := rounded_area rows cols (n:=D*(a*c)) le_rfl
    rw [mul_assoc]
    apply Nat.le_trans (Nat.add_le_add (ticks_bound le t)
      (Nat.mul_le_mul_left 10 (area_power (max_le_iff.mp le).2 t)))
    rw [← add_mul,show 1+10*t+10 = 11+10*t by omega]
    exact Nat.mul_le_mul_left _ up
  have overhead := setup_amortized hh budget hs size _ (len_bound l).1 fast
  rw [Program.elapsed,rootRate,add_mul,add_mul (Z*_),← add_assoc,
    mul_assoc (128+_)]
  exact Nat.add_le_add (Nat.add_le_add init overhead) (Nat.mul_le_mul (chip_slot fast) copies)

def Amplified (l : List (Digit A)) (F : Program) (C h a b c t d e f z k : ℕ) : Prop :=
  let g := lanes h (lengthBits 0 l)
  F.Fits a b c ∧ ∀ W, capacity h C ≤ W → ∃ p : Chip (2*C),
    p.Small h ∧ z + F.elapsed p h g l.length a b c t ≤ k ∧
    ∀ (D : Instance l) (x : Grid d e → A) (y : Grid e f → A),
      F.amplify p W h g l.length (lengthBits 0 l) a b c t d e f
        D.input (binary l g x) (binary l g y) =
      binary l g (matrix (bi D.op) x y)

theorem from_root {D Z z r : ℕ} (hh : 0 < h) (budget : 2^(16*h) ≤ d*f) (long : h ≤ f)
    (hs : 0 < lengthBits 0 l) (size : lengthBits 0 l ≤ C*h) (ok : Valid l)
    (ha : 0 < a) (hc : 0 < c) (rows : RoundedRoot d t a) (inner : e ≤ b^t)
    (cols : RoundedRoot (blocks f (lanes h (lengthBits 0 l))) t c)
    (Q : MM a b c) (good : Q.Correct) (side : area a b c ≤ D*(a*c))
    (work : Q.work ≤ D*(a*c)) (initial : z ≤ Z*(a*c)^r) (power : r ≤ t) :
    Amplified l (machine Q) C h a b c t d e f z
      (rootRate t C D Z * 4 * blocks (d*f*lengthBits 0 l) h) := by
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
  obtain ⟨p,small,correct⟩ := compile room fit (layout_valid l g ok)
  refine ⟨p,small,?_,fun D x y => amplify_correct D correct hs hg
    ((small_groups hh _).trans long) ha hc Q good t rows.1 inner cols.1 x y⟩
  have bound : (machine Q).width a b c ≤ D*(a*c) := by
    rw [Program.width,machine,work_lower]
    exact max_le work side
  apply Nat.le_trans (raised_time hh budget hs size ha hc rows cols small bound initial power)
  rw [mul_assoc (rootRate ..) 4]
  exact Nat.mul_le_mul_left _ (PackedRam.total_groups d hh hs size
    (long.trans (Nat.le_mul_of_pos_right f hs)))

end
end ThinMatmul.WordRAM
