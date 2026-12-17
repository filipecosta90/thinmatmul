import Shape
import ZeroTilt
import ThinMatmul.ClockPair

/-! Appendix G. A move decreases one of the three legs and exchanges
floor(s/u) of each other population of size s to that leg. -/

set_option autoImplicit false

namespace ThinMatmul.Aspect.Splits
open MultiState (Leg)
open RunClock (Counts Rule)
open Shape (rotate)
open ThinMatmul.Dyadic (Pair frac)
open PackedHistory (Batch)
noncomputable section

abbrev Choice := Pair → Leg

def idx : Leg → Fin 3 | .x => 0 | .y => 1 | .z => 2
def loc (c : Counts) : Leg → ℕ | .x => c.x | .y => c.y | .z => c.z
def all (c : Counts) := c.x + c.y + c.z

def side (i : Leg) := decide (i = .z)
def turn (i : Leg) := decide (i ≠ .x)
def localize (i : Leg) (c : Counts) :=
  let a := c.side (side i)
  if turn i then a.turn else a
def globalize (i : Leg) (c : Counts) :=
  (if turn i then c.turn else c).side (side i)

def action (q : Pair) (i : Leg) : Rule :=
  ⟨(· / q.u),fun _ => Nat.div_le_self _ _,if side i then 1 else 2,
    if turn i then 0 else if side i then 2 else 1⟩

def move (q : Pair) (i : Leg) (c : Counts) :=
  globalize i ((action q i).step (localize i c))

def split (q : Pair) (i : Leg) (c : Counts) : List Batch :=
  [(action q i).Y (localize i c),(action q i).Z (localize i c)]

def load (i : Leg) (c : Counts) (j : Leg) : ℕ :=
  (if i = rotate j then loc c (rotate (rotate j)) else 0) +
  (if i = rotate (rotate j) then loc c (rotate j) else 0)

variable {q : Pair} {b : Batch} {s : ℕ} {c : Counts}

theorem load_eq (q : Pair) (i : Leg) (c : Counts) (j : Leg) :
    ((split q i c).map fun b => if b.held = idx j then b.s else 0).sum = load i c j := by
  cases i <;> cases j <;>
    simp [split,action,localize,side,turn,Rule.Y,Rule.Z,Counts.turn,Counts.side,
      load,loc,rotate,idx]

theorem split_stats (i : Leg) (c : Counts) (h : b ∈ split q i c) :
    b.s ≤ all c ∧ b.k = b.s/q.u := by
  simp only [split,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> cases i <;>
    simp [Rule.Y,Rule.Z,localize,side,turn,Counts.turn,Counts.side,action,all] <;> omega

theorem load_max (i j : Leg) (c : Counts) : load i c j ≤ all c := by
  cases i <;> cases j <;> simp [load,loc,rotate,all] <;> omega

theorem move_all (q : Pair) (i : Leg) (c : Counts) : all (move q i c) = all c := by
  have := Nat.div_le_self c.x q.u
  have := Nat.div_le_self c.y q.u
  have := Nat.div_le_self c.z q.u
  cases i <;>
    simp [action,move,globalize,localize,side,turn,Rule.step,Counts.turn,Counts.side,all] <;> omega

theorem exchanged (hq : q.Valid) (r : ℕ) :
    ((r/q.u:ℕ):ℝ) ≤ frac ℝ q * r ∧ frac ℝ q * r ≤ ((r/q.u:ℕ):ℝ) + 1 := by
  have u : 0 < q.u := lt_of_lt_of_le (by decide) hq.1
  have p : 0 < (q.u:ℝ) := by positivity
  rw [frac,one_div,inv_mul_eq_div]
  refine ⟨(le_div_iff₀ p).mpr ?_,(div_le_iff₀ p).mpr ?_⟩
  · exact_mod_cast Nat.div_mul_le_self r q.u
  · have a := Nat.lt_mul_div_succ r u
    rw [Nat.mul_comm] at a
    exact_mod_cast a.le

theorem move_rate (hq : q.Valid) (i j : Leg) (c : Counts) :
    |(loc (move q i c) j:ℝ) -
      ((1-frac ℝ q)*loc c j + frac ℝ q*Gains.bit ℝ i j*all c)| ≤ 2 := by
  have x := exchanged hq c.x
  have y := exchanged hq c.y
  have z := exchanged hq c.z
  cases i <;> cases j <;> rw [abs_le] <;>
    simp [action,move,globalize,localize,side,turn,Rule.step,Counts.turn,Counts.side,all,
      loc,Gains.bit,Nat.cast_sub (Nat.div_le_self _ _)] <;> constructor <;> linarith

end
end ThinMatmul.Aspect.Splits
