import RamCost
/-! A finite packed RAM bound. The resulting program is independent
of the input multiplication table and of both matrices. Its complete
clock includes expansion of the supplied generator products, all
lookup-table programs, and contiguously packed row-major I/O. The
separate task of generating the program from dimensions is not charged
in this theorem. -/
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


def Program.execute (F : Program) (p : Chip C) (W h g d s a b c : ℕ) (T X Y : List ℕ) :=
  unalign s g a c (F.solve p W h g d s T (singles s g (a*b) X) (align s g b c Y))

theorem execute_correct (D : Instance l) (good : p.Correct W h (layout l g))
    (hs : 0 < lengthBits 0 l) (hg : 0 < g) (hc : g ≤ c)
    (Q : MM a b (blocks c g)) (ok : Q.Correct)
    (x : Grid a b → A) (y : Grid b c → A) :
    (machine Q).execute p W h g l.length (lengthBits 0 l) a b c
      D.input (binary l g x) (binary l g y) =
    binary l g (matrix (bi D.op) x y) := by
  rw [Program.execute,singles_eq hs hg,align_eq hs hg,solve_correct D good Q ok,unalign_eq hs hg hc]

def capacity (h C : ℕ) := 2^((4*C+8)*h)

def Ready (h C : ℕ) (l : List (Digit A)) (a b c K : ℕ) : Prop :=
  let g := lanes h (lengthBits 0 l)
  ∃ F : Program, F.Fits a b (blocks c g) ∧
    ∀ W, capacity h C ≤ W → ∃ p : Chip (2*C),
      p.Small h ∧ F.time p h g l.length a b c ≤ K ∧
      ∀ (D : Instance l) (x : Grid a b → A) (y : Grid b c → A),
        F.execute p W h g l.length (lengthBits 0 l) a b c
          D.input (binary l g x) (binary l g y) =
        binary l g (matrix (bi D.op) x y)

theorem Ready.increase {K K' : ℕ} (r : Ready h C l a b c K) (le : K ≤ K') :
    Ready h C l a b c K' := by
  obtain ⟨F,fit,all⟩ := r
  refine ⟨F,fit,fun W big => ?_⟩
  obtain ⟨p,small,time,run⟩ := all W big
  exact ⟨p,small,time.trans le,run⟩

theorem packed_rate {D : ℕ} (hh : 0 < h) (budget : 2^(16*h) ≤ a*c) (long : h ≤ c)
    (hs : 0 < lengthBits 0 l) (size : lengthBits 0 l ≤ C*h) (ok : Valid l)
    (rows : b ≤ a) (cols : b ≤ blocks c (lanes h (lengthBits 0 l)))
    (Q : MM a b (blocks c (lanes h (lengthBits 0 l)))) (good : Q.Correct)
    (work : Q.work ≤ D*(a*blocks c (lanes h (lengthBits 0 l)))) :
    Ready h C l a b c (rate C D * (a*blocks c (lanes h (lengthBits 0 l)))) := by
  let g := lanes h (lengthBits 0 l)
  have hg := PackedRam.lanes_pos h (lengthBits 0 l)
  have big : 0 < C := Nat.pos_of_mul_pos_right (hs.trans_le size)
  have fit : lengthBits 1 (layout l g) ≤ 2*C*h := by
    refine (len_bound _).2.trans ?_
    rw [bits_layout,mul_assoc 2 C]
    exact Nat.mul_le_mul_left _ (lane_bits hs size).2
  refine ⟨machine Q,machine_fits Q,fun W hw => ?_⟩
  have room : Room h (2*C) W :=
    room_of_capacity hh (by omega) (by rw [← mul_assoc];exact hw)
  obtain ⟨p,small,correct⟩ := compile room fit (layout_valid l g ok)
  exact ⟨p,small,time_bound hh budget hs size _ (len_bound l).1 small rows cols Q work,
    fun D x y => execute_correct D correct hs hg ((small_groups hh _).trans long) Q good x y⟩

theorem packed {D : ℕ} (hh : 0 < h) (budget : 2^(16*h) ≤ a*c) (long : h ≤ c)
    (hs : 0 < lengthBits 0 l) (size : lengthBits 0 l ≤ C*h) (ok : Valid l)
    (rows : b ≤ a) (cols : b ≤ blocks c (lanes h (lengthBits 0 l)))
    (Q : MM a b (blocks c (lanes h (lengthBits 0 l)))) (good : Q.Correct)
    (work : Q.work ≤ D*(a*blocks c (lanes h (lengthBits 0 l)))) :
    Ready h C l a b c (tariff C D * blocks (a*c*lengthBits 0 l) h) := by
  refine (packed_rate hh budget long hs size ok rows cols Q good work).increase ?_
  rw [tariff,mul_assoc]
  exact Nat.mul_le_mul_left _ (PackedRam.total_groups a hh hs size
    (long.trans (Nat.le_mul_of_pos_right c hs)))

end
end ThinMatmul.WordRAM
