import ThinMatmul.ReaderSwapClasses
import ThinMatmul.Descent

/-!
# Preserving the class digit

Rounding makes both decompositions exact. The permutation swaps a class
digit with the residue of a shared index. Its inverse is the same swap.
On either return branch the new pair of digits determines the repetition
and the returned coordinate. On the diagonal the old class digit survives.
-/

namespace ThinMatmul.ReaderSwap
open ThinMatmul.Copies
variable {a v c n : Nat} {second branch : Bool}

def join (d : a ∣ v) (b : Fin (v/a)) (y : Fin a) : Fin v :=
  Fin.cast (Nat.div_mul_cancel d) (combine b y)

def block (ha : 0 < a) (d : a ∣ v) (z : Fin v) : Fin (v/a) :=
  major ha (Fin.cast (Nat.div_mul_cancel d).symm z)

def digit (ha : 0 < a) (d : a ∣ v) (z : Fin v) : Fin a :=
  minor ha (Fin.cast (Nat.div_mul_cancel d).symm z)

@[simp] theorem join_block_digit (ha : 0 < a) (d : a ∣ v) (z : Fin v) :
    join d (block ha d z) (digit ha d z) = z := by
  unfold block digit join
  rw [join_split]
  exact Fin.ext rfl

@[simp] theorem block_join (ha : 0 < a) (d : a ∣ v) (b : Fin (v/a)) (y : Fin a) :
    block ha d (join d b y) = b := major_combine ha b y

@[simp] theorem digit_join (ha : 0 < a) (d : a ∣ v) (b : Fin (v/a)) (y : Fin a) :
    digit ha d (join d b y) = y := minor_combine ha b y

def swap (ha : 0 < a) (d : a ∣ v) (z : Fin a × Fin v) : Fin a × Fin v :=
  (digit ha d z.2,join d (block ha d z.2) z.1)

theorem swap_twice (ha : 0 < a) (d : a ∣ v) (z : Fin a × Fin v) :
    swap ha d (swap ha d z) = z := by
  simp [swap]

theorem swap_value (ha : 0 < a) (d : a ∣ v) (b : Fin (v/a)) (x y : Fin a) :
    swap ha d (x,join d b y) = (y,join d b x) := by
  simp [swap]

/-- Reindex by the arriving branch's width, which may differ from the
    departing class's width. -/
def redistribute (ha : 0 < a) (d : a ∣ v) (z : Fin v × Fin c) :
    Fin a × Fin (v/a*c) := (digit ha d z.1,combine (block ha d z.1) z.2)

def recover (d : a ∣ v) (hc : 0 < c) (z : Fin a × Fin (v/a*c)) :
    Fin v × Fin c := (join d (major hc z.2) z.1,minor hc z.2)

theorem redistribute_recover (ha : 0 < a) (d : a ∣ v) (hc : 0 < c)
    (z : Fin a × Fin (v/a*c)) : redistribute ha d (recover d hc z) = z := by
  simp [redistribute,recover]

theorem recover_redistribute (ha : 0 < a) (d : a ∣ v) (hc : 0 < c)
    (z : Fin v × Fin c) : recover d hc (redistribute ha d z) = z := by
  simp [redistribute,recover]

theorem diagonal (ha : 0 < a) (d : a ∣ v) (z : Fin a × Fin v) (r : Fin c) :
    redistribute ha d ((swap ha d z).2,r) = (z.1,combine (block ha d z.2) r) := by
  simp [redistribute,swap]

def width (second branch : Bool) (n : Nat) := if branch then a1 second n else a0 second n

def mult (second branch : Bool) (n : Nat) := if branch then 1 else p second n+1

def returned (second branch : Bool) (n : Nat) := (n+1)*mult second branch n

def next (second branch : Bool) (n v : Nat) :=
  v / width second branch n * returned second branch n

def chunk (second : Bool) (n : Nat) := a0 second n*a1 second n

def rounded (second : Bool) (n v : Nat) := chunk second n * (v / chunk second n)

theorem width_pos (hn : 0 < n) : 0 < width second branch n := by
  unfold width a0 a1
  split
  · split <;> omega
  · exact Nat.mul_pos (Nat.succ_pos _) hn

theorem round_divides (second branch : Bool) (n v : Nat) :
    width second branch n ∣ rounded second n v := by
  apply Nat.dvd_trans _ (Nat.dvd_mul_right _ _)
  unfold width chunk
  split
  · exact Nat.dvd_mul_left _ _
  · exact Nat.dvd_mul_right _ _

theorem round_loss (hn : 0 < n) (second : Bool) (v : Nat) :
    rounded second n v ≤ v ∧ v < rounded second n v + chunk second n := by
  have pos : 0 < chunk second n :=
    Nat.mul_pos (width_pos (second := second) (branch := false) hn)
      (width_pos (second := second) (branch := true) hn)
  unfold rounded
  have := Nat.mod_add_div v (chunk second n)
  have := Nat.mod_lt v pos
  omega

theorem proportion (d : width second branch n ∣ v) :
    width second branch n * next second branch n v =
      (n+1)*v*mult second branch n := by
  have h := Nat.div_mul_cancel d
  unfold next returned
  rw [← Nat.mul_assoc, Nat.mul_comm (width second branch n), h]
  grind

theorem growth (d : width second branch n ∣ v) :
    if second = false ∧ branch = true then next second branch n v = v
    else next second branch n v*n = v*(n+1) := by
  have h := proportion d
  cases branch with
  | false =>
    simp only [Bool.false_eq_true, and_false, ↓reduceIte]
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (p second n))
    change ((p second n+1)*n)*next second false n v = (n+1)*v*(p second n+1) at h
    grind
  | true =>
    cases second with
    | false =>
      change (n+1)*next false true n v = (n+1)*v*1 at h
      rw [Nat.mul_one] at h
      simpa using Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h
    | true =>
      change n * next true true n v = (n+1)*v*1 at h
      simp
      grind

end ThinMatmul.ReaderSwap
