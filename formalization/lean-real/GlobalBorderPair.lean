import BoundaryTail
import BorderTrack
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4800
noncomputable section
namespace ThinMatmul.Border.Global
open Dyad Tail
variable {n a b s r : ℕ} {l : List Dyadic.Pair} {jobs : Jobs} {v : Box}

def aim : Mark → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

def rewardLeg : Mark → Fin 3
  | none => 0
  | some false => 2
  | some true => 1

def RightSize (v : Box) (u : ℕ) := v 0 = u ∧ v 0 + 1 = v 1 + v 2

structure RightStep (t : Track s) (r k : ℕ) (m : Tail.Move) : Prop where
  target : t.y k = aim m.aim
  prob : t.prob k = m.chance (1/2)
  inv : m.chance (1/2) * ((t.p k : ℝ) + if m.aim = none then 0 else 2) = 1
  cap : t.p k ≤ 2*r
  sum : t.v k 0 + (if m.aim = none then 0 else t.h k) + 1 = t.v k 1 + t.v k 2

structure Matches (t : Track s) (r : ℕ) (code : List Tail.Move) : Prop where
  length : s = code.length
  step : ∀ k (hk : k < code.length), RightStep t r k code[k]

theorem Matches.push {t : Track s} {code : List Tail.Move} {m : Tail.Move}
    (g : Matches t r code) (d : t.Push) (h : RightStep (t.load d) r 0 m) :
    Matches (t.load d) r (m::code) := by
  refine ⟨by simp [g.length],?_⟩
  intro k hk
  cases k with
  | zero => exact h
  | succ k => exact show RightStep (t.load d) r (k+1) (code[k]'(by simpa using hk)) from
      (by obtain ⟨a,b,c,d',e⟩ := g.step k (by simpa using hk); exact ⟨a,b,c,d',e⟩)

theorem first_inv {p : Dyadic.Pair} (hp : p.Valid) :
    Gains.A (Dyadic.frac ℝ p) (1/2) * ((2*p.u-1:ℕ):ℝ) = 1 := by
  have hu := hp.1
  have hp' : (2:ℝ) ≤ p.u := by exact_mod_cast hu
  rw [(reference _).1,Gains.A₀,Dyadic.frac,Nat.cast_sub (by omega)]
  push_cast
  have er : (0:ℝ) < 2 - 1 / p.u := by
    have e : 2 * (1 / (p.u:ℝ)) ≤ 1 := (Dyadic.frac_spec (K:=ℝ) hp).2.1
    linarith
  rw [div_mul_eq_mul_div,div_eq_iff er.ne']
  field_simp

theorem last_inv {p : Dyadic.Pair} (hp : p.Valid) :
    Gains.B (Dyadic.frac ℝ p) (1/2) * (((2*p.u-2:ℕ):ℝ)+2) = 1 := by
  have hu := hp.1
  have hp' : (2:ℝ) ≤ p.u := by exact_mod_cast hu
  rw [Gains.B,Dyadic.frac,Nat.cast_sub (by omega)]
  push_cast
  field_simp
  ring

end ThinMatmul.Border.Global
