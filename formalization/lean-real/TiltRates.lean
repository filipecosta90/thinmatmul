import TiltBasics

/-! Exact rates of the two integer clock rules, and their one-step
comparison with the fractional trajectory for arbitrary allowed tilt. -/

set_option autoImplicit false

namespace ThinMatmul.TiltGains
open RunClock RealScores
open ThinMatmul.Dyadic (Pair frac)
open Gains (bit step A B)
open ActualGains (time score coord total)
noncomputable section

variable {n M s : ℕ} {p : Pair} {z : Pair → Bool}

abbrev tilt (n M : ℕ) := (M:ℝ)/n
abbrev fraction (n M : ℕ) := 1/2 + tilt n M

theorem narrow (hn : 257 ≤ n) (hm : M^2 ≤ n) :
    0 ≤ tilt n M ∧ tilt n M ≤ 1/16 := by
  have big : 256 ≤ (n:ℝ) := by exact_mod_cast (show 256 ≤ n by omega)
  have sz : (M:ℝ)^2 ≤ n := by exact_mod_cast hm
  refine ⟨by unfold tilt; positivity,?_⟩
  rw [tilt,div_le_iff₀ (show 0 < (n:ℝ) by linarith)]
  nlinarith

theorem fraction_bounds (hn : 257 ≤ n) (hm : M^2 ≤ n) :
    0 < fraction n M ∧ fraction n M ≤ 9/16 := by
  obtain ⟨a,b⟩ := narrow hn hm
  unfold fraction
  constructor <;> linarith

private theorem division (a b : ℕ) (h : 0 < b) :
    (↑(a/b) : ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b < (↑(a/b):ℝ)+1 := by
  have hb : (0:ℝ) < b := by positivity
  rw [le_div_iff₀ hb,div_lt_iff₀ hb]
  constructor
  · exact_mod_cast Nat.div_mul_le_self a b
  · have u := Nat.mod_add_div a b
    rw [Nat.mul_comm b] at u
    exact_mod_cast (show a < (a/b+1)*b by rw [Nat.succ_mul]; have := Nat.mod_lt a h; omega)

theorem rounded_exact (hn : 257 ≤ n) (hm : M^2 ≤ n) (hp : p.Valid)
    (i : Bool) (m : ℕ) :
    let k : ℝ := ((cfg n M z).rule p i).number m
    let w := (m:ℝ) * (if i then B (time p) (fraction n M) else A (time p) (fraction n M))
    k ≤ w ∧ w < k+1 := by
  have hu := hp.1
  have h := PackedPool.freq_bound (by omega : 4 ≤ n) hm
  have h' : n+2*M < 2*n*p.u := by
    have := Nat.mul_le_mul_left (2*n) hu
    omega
  have npos : 0 < n := by omega
  have upos : 0 < p.u := by omega
  simp only [Config.rounded (cfg n M z) p (by exact show 4 ≤ n by omega) hm hp]
  cases i
  · simp only [Config.raw,Bool.false_eq_true,↓reduceIte]
    have e : (m:ℝ) * A (time p) (fraction n M) =
        ((m*(2*n-(n+2*M)):ℕ):ℝ) / ((2*n*p.u-(n+2*M):ℕ):ℝ) := by
      simp only [time,frac,A,fraction,tilt,Nat.cast_sub h,Nat.cast_sub h'.le,
        Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
      field_simp
    rw [e]
    exact division _ _ (Nat.sub_pos_of_lt h')
  · simp only [Config.raw,↓reduceIte]
    have e : (m:ℝ) * B (time p) (fraction n M) =
        ((m*(n+2*M):ℕ):ℝ) / ((2*n*p.u:ℕ):ℝ) := by
      simp only [time,frac,B,fraction,tilt,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
      field_simp
    rw [e]
    exact division _ _ (by positivity)

theorem rounded (hn : 257 ≤ n) (hm : M^2 ≤ n) (hp : p.Valid)
    (i : Bool) (m : ℕ) :
    |(((cfg n M z).rule p i).number m:ℝ) - m *
      (if i then B (time p) (fraction n M) else A (time p) (fraction n M))| ≤ 1 := by
  have h := rounded_exact (z:=z) hn hm hp i m
  rw [abs_le]
  constructor <;> linarith [h.1,h.2]

def mid (n M : ℕ) (z : Pair → Bool) (p : Pair) (c : Counts) :=
  ((cfg n M z).rule p false).step c

private theorem conserve (r : Rule) (c : Counts) : total (r.step c) = total c := by
  have := r.fit c.y
  have := r.fit c.z
  unfold Rule.step total
  dsimp
  omega

private theorem side (c : Counts) (i : Bool) : total (c.side i) = total c := by
  cases i <;> simp [Counts.side,total]
  omega

private theorem turn (c : Counts) : total c.turn = total c := by
  simp [Counts.turn,total,add_comm]

theorem advance_total (p : Pair) (c : Counts) :
    total ((cfg n M z).advance p c) = total c := by
  simp only [Config.advance,Config.next,turn,side,conserve]

theorem first (hn : 257 ≤ n) (hm : M^2 ≤ n) (hp : p.Valid) (c : Counts) (j : Bool) :
    |(coord (mid n M z p c) j:ℝ) - (coord c j:ℝ)*(1 - A (time p) (fraction n M))| ≤ 1 := by
  let f := (cfg n M z).rule p false
  have eq : coord (mid n M z p c) j = coord c j - f.number (coord c j) := by
    cases j <;> rfl
  rw [eq,Nat.cast_sub (f.fit _),abs_le]
  have h := abs_le.mp (rounded (z := z) hn hm hp false (coord c j))
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  dsimp only [f]
  constructor <;> linarith

private theorem second (hn : 257 ≤ n) (hm : M^2 ≤ n) (hp : p.Valid) (c : Counts) (j : Bool) :
    |(coord ((cfg n M z).advance p c) j:ℝ) -
      ((coord (mid n M z p c) j:ℝ)*(1-B (time p) (fraction n M)) + total c*(B (time p) (fraction n M))*bit ℝ (z p) j)| ≤ 2 := by
  let g := (cfg n M z).rule p true
  let m := mid n M z p c
  have r (b : ℕ) : |(g.number b:ℝ)-b*(B (time p) (fraction n M))| ≤ 1 := rounded hn hm hp true b
  have a := abs_le.mp (r m.x)
  have b := abs_le.mp (r m.y)
  have d := abs_le.mp (r m.z)
  have e : total c = total m := (conserve _ _).symm
  have eq : (cfg n M z).advance p c = (g.step (m.side (z p)).turn).turn.side (z p) := by
    unfold Config.advance Config.next
    change (g.step (((cfg n M z).rule p false).step (c.side (z p))).turn).turn.side (z p) = _
    generalize z p = i
    have aux (f : Rule) (w : Counts) : f.step (w.side i) = (f.step w).side i := by
      cases i <;> simp [Rule.step,Counts.side,add_comm]
    rw [aux]
    rfl
  rw [eq,e,abs_le]
  generalize z p = i
  cases i <;> cases j <;>
    simp only [coord,Counts.side,Counts.turn,Rule.step,total,Gains.bit, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte,Nat.cast_add,Nat.cast_sub (g.fit _)] <;>
    constructor <;> linarith


def diff (n M : ℕ) (c : Counts) (v : Bool → ℝ) (j : Bool) : ℝ :=
  |(coord c j:ℝ) - total c * fraction n M*v j|

theorem track (hn : 257 ≤ n) (hm : M^2 ≤ n) (hp : p.Valid) (c : Counts) (j : Bool)
    (v : Bool → ℝ) (ht : 0 < time p) (hu : 2*time p ≤ 1) :
    diff n M ((cfg n M z).advance p c) (fun k => Gains.update (time p) (Gains.bit ℝ (z p) k) (v k)) j
      ≤ (1-time p)*diff n M c v j + 3 := by
  have a := abs_le.mp (first (z := z) hn hm hp c j)
  have b := abs_le.mp (second (z := z) hn hm hp c j)
  obtain ⟨hf,hf'⟩ := fraction_bounds hn hm
  have less : fraction n M < 1 := by linarith
  have m : 0 ≤ 1 - B (time p) (fraction n M) :=
    sub_nonneg.mpr (Gains.tilted ht hu hf less).2.2.2.le
  have e : (coord c j:ℝ) * (1 - A (time p) (fraction n M)) * (1 - B (time p) (fraction n M)) =
      coord c j * (1-time p) := by
    rw [mul_assoc, (Gains.pair_update ht hu hf less 0 0 0).1]
  have d := abs_le.mp (le_refl (diff n M c v j))
  simp only [diff,advance_total,Gains.update,abs_le]
  unfold diff at d
  have l := mul_le_mul_of_nonneg_left d.1 (show 0 ≤ 1-time p by linarith)
  have u := mul_le_mul_of_nonneg_left d.2 (show 0 ≤ 1-time p by linarith)
  unfold B at *
  have upper : 1 - fraction n M * time p ≤ 1 := sub_le_self _ (by positivity)
  constructor <;> linarith [mul_le_mul_of_nonneg_right a.1 m,mul_le_mul_of_nonneg_right a.2 m]

private theorem ordinary {t : ℝ} (ht : 0 < t) (hu : 2*t ≤ 1) (hf : Gains.Fine t) :
    |step logarithm t| ≤ 2*t ∧ |step logarithm t*(1-t/(2-t))-t| ≤ 5*t^3 := by
  have h : 0 < 2-t := by linarith
  have a : 0 ≤ 1-t/(2-t) := sub_nonneg.mpr ((div_le_one h).mpr (by linarith))
  have b : 1-t/(2-t) ≤ 1 := sub_le_self _ (by positivity)
  constructor
  · have approx := Gains.step_approx logarithm hu hf
    unfold Gains.Within Gains.approx at approx
    have d : 2*t^2 ≤ t := by nlinarith
    have f : 2*t^3 ≤ t^2 := by nlinarith [mul_le_mul_of_nonneg_left d ht.le]
    rw [abs_le]
    constructor <;> linarith [sq_nonneg t]
  · have m := Gains.midpoint_error logarithm ht hu hf
    have eq : Gains.W t*(1-t/(2-t)) - t = -(t^3/(2-t)^2) := by
      unfold Gains.W
      have : 0 < 1-t/2 := by linarith
      field_simp
      ring
    have r : t^3/(2-t)^2 ≤ t^3 := div_le_self (by positivity) (by nlinarith)
    have g := mul_le_mul_of_nonneg_right m.1 a
    have k := mul_le_mul_of_nonneg_right m.2 a
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ 4*t^3 by positivity),
      show 0 ≤ t^3/(2-t)^2 by positivity,show 0 ≤ t^3 by positivity]


theorem accuracy {t : ℝ} (hn : 257 ≤ n) (hm : M^2 ≤ n)
    (ht : 0 < t) (hu : 2*t ≤ 1) (hf : Gains.Fine t) :
    |step logarithm t| ≤ 2*t ∧
    |step logarithm t*(1-A t (fraction n M))-t| ≤ 5*t^3 + 4*tilt n M*t^2 := by
  obtain ⟨h,h'⟩ := ordinary ht hu hf
  obtain ⟨p,q⟩ := fraction_bounds hn hm
  have a := Gains.tilted ht hu p (show fraction n M < 1 by linarith)
  have base := (Gains.base_le ht hu).1
  have pos := (Gains.probabilities ht hu).1
  have e := (Gains.tilt_diff ht hu p (show fraction n M < 1 by linarith)).1
  have u : Gains.A₀ t - A t (fraction n M) =
      2 * tilt n M * (Gains.A₀ t * (1-A t (fraction n M))) := by
    unfold fraction at *
    linarith
  have l : 0 ≤ Gains.A₀ t * (1-A t (fraction n M)) :=
    mul_nonneg pos.le (sub_nonneg.mpr a.2.1.le)
  have g : Gains.A₀ t * (1-A t (fraction n M)) ≤ t :=
    (mul_le_of_le_one_right pos.le (sub_le_self _ a.1.le)).trans base
  have nn := (narrow hn hm).1
  have gap : |Gains.A₀ t - A t (fraction n M)| ≤ 2 * tilt n M * t := by
    rw [u,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left g (by positivity)
  have d := mul_le_mul h gap (abs_nonneg _) (by positivity)
  rw [← abs_mul] at d
  refine ⟨h,?_⟩
  change |step logarithm t*(1-Gains.A₀ t)-t| ≤ _ at h'
  rw [abs_le] at h' d ⊢
  constructor <;> linarith

end
end ThinMatmul.TiltGains
