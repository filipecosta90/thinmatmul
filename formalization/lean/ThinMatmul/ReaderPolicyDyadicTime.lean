import ThinMatmul.ReaderPolicyDyadicDual

/-!
# Locating reader digits in the batch schedule

Every root uses the same clock, with two possible outputs on each
move. A visit consists of two moves, giving four ticks. Each tick
has one digit per root, even when the current batch is empty.
-/
namespace ThinMatmul.ReaderPolicy.DyadicBlock
open Lean.Grind BlockVariance BlockVariance.Reader
open ReaderResidue (Shape)
open PackedHistory (Batch History Policy)
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a : Reader K N}

theorem atIndex (l : List (Reader K N)) (r : Nat) (lt : r < l.length) :
    ∃ (a : Reader K N) (i : Cursor a l), i.index = r := by
  induction l generalizing r with
  | nil => contradiction
  | cons a l ih =>
    cases r with
    | zero => exact ⟨a,.here,rfl⟩
    | succ r =>
      obtain ⟨b,i,rfl⟩ := ih r (Nat.lt_of_succ_lt_succ lt)
      exact ⟨b,.later a i,rfl⟩

theorem frame_lt {bs : List Batch} (P : Policy Nat bs) (w : History bs)
    (u : List (List Nat)) (t : Nat) (f : Frame Nat) (e : ideal P w u t = some f) :
    t < bs.length := by
  induction bs generalizing u t with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨r,w⟩ := w
    cases t with
    | zero => exact Nat.succ_pos _
    | succ t => exact Nat.succ_lt_succ (ih (P (A.exchange r)) w _ _ e)

/-- Number of ticks on the common clock, one per possible output. -/
def ticks (b : Nat) (bands : List Nat) : Nat := (Dual.perRoot b bands).length

theorem ticks_append (b : Nat) (u v : List Nat) :
    ticks b (u ++ v) = ticks b u + ticks b v := by
  rw [ticks,Dual.append,List.length_append]; rfl

theorem ticks_eq (b : Nat) (bands : List Nat) :
    ticks b bands = 4*(bands.map (fun t => Dyadic.visits t b)).sum := by
  rw [ticks,Dual.length,perRoot_size]; omega

theorem ticks_reverse (b : Nat) (bands : List Nat) :
    ticks b bands.reverse = ticks b bands := by
  rw [ticks_eq,ticks_eq,List.map_reverse,List.sum_reverse]

theorem ticks_short (b : Nat) (bands : List Nat) :
    ticks b bands ≤ 4*2^b*bands.length := by
  induction bands with
  | nil => simp [ticks_eq]
  | cons t bands ih =>
    have ub : Dyadic.visits t b ≤ 2^b :=
      Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
    rw [ticks_eq,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    rw [ticks_eq] at ih
    omega

/-- Digit count in units of d for an array with 2d roots.
This counts two roots' worth of operations per unit. -/
def slots (b : Nat) (bands : List Nat) : Nat := 2*ticks b bands

theorem slots_append (b : Nat) (u v : List Nat) :
    slots b (u ++ v) = slots b u + slots b v := by
  rw [slots,ticks_append,Nat.mul_add]; rfl

theorem slots_eq (b : Nat) (bands : List Nat) :
    slots b bands = 8*(bands.map (fun t => Dyadic.visits t b)).sum := by
  rw [slots,ticks_eq]; omega

theorem slots_short (b : Nat) (bands : List Nat) :
    slots b bands ≤ 8*2^b*bands.length := by
  rw [slots,show 8 = 2*4 by decide,Nat.mul_assoc 2 4,Nat.mul_assoc 2]
  exact Nat.mul_le_mul_left _ (ticks_short b bands)

namespace Dual
variable (K : Type u) [CommRing K]
    (d b : Nat) (bands : List Nat) (hn : 2 ≤ N) (hr : 2^b ≤ N) (ps : List (Shape N))

theorem make_ticks {a : Reader K N} (i : Cursor a (make K b bands hn hr ps)) :
    a.m = ticks b bands := by
  rw [make_digits K b bands hn hr ps i,ticks,length]

theorem make_time {a : Reader K N} (i : Cursor a (make K b bands hn hr ps)) (k : Fin a.m) :
    (clock _).time i k < ticks b bands :=
  Nat.lt_of_lt_of_eq k.isLt (make_ticks K b bands hn hr ps i)

theorem time (p : Shape N) {a : Reader K N}
    (i : Cursor a (readers K d b bands p hn hr)) (k : Fin a.m) :
    (clock _).time i k < ticks b bands :=
  make_time K b bands hn hr _ i k

theorem time_range (u v : List Nat) {a : Reader K N}
    (i : Cursor a (make K b (u++v++bands) hn hr ps)) (k : Fin a.m) :
    (ticks b u ≤ (clock _).time i k ∧
      (clock _).time i k < ticks b u + ticks b v) ↔
    (perRoot b u).length ≤ k.val ∧ k.val < (perRoot b u).length + (perRoot b v).length :=
  Iff.rfl

/-- Coverage requires only valid root indices and enough time.
Active lists may change after each exchange. -/
theorem covers {bs : List Batch} (leg : Fin 3)
    (P : Policy Nat bs) (w : History bs) (clocked : bs.length ≤ ticks b bands)
    (bound : ∀ t f, ideal P w [] t = some f → ∀ r, f.reads leg r → r < ps.length) :
    (clock (make K b bands hn hr ps)).Covers leg P w := by
  intro t f e r read
  have early := Nat.lt_of_lt_of_le (frame_lt P w [] t f e) clocked
  obtain ⟨a,i,rfl⟩ := atIndex (make K b bands hn hr ps) r
    (by rw [make_size]; exact bound t f e r read)
  exact ⟨a,i,⟨t,by rw [make_ticks K b bands hn hr ps i]; exact early⟩,rfl,rfl⟩

end Dual
end ThinMatmul.ReaderPolicy.DyadicBlock
