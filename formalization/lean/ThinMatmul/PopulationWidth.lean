import ThinMatmul.Population

/-!
A finite lower bound on the sum of the YZ batch gains of the
two mirrored families in the four-label construction. The first floors only increase
the surviving non-X mass. The second X floor costs less than one.
The resulting signed errors telescope directly.
-/
namespace ThinMatmul.Population
open Lean.Grind OrderedRing Gains ThinMatmul.Dyadic
universe v
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {a : Turn} {t : K}

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cast_outside (v : Pop) : (v.outside:K) = (v.y:K) + v.z := Semiring.natCast_add _ _
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cast_total (v : Pop) : (v.total:K) = (v.x:K) + v.outside := Semiring.natCast_add _ _

theorem mid_rounding (ok : a.step.Valid) :
    let t := frac K a.step
    let error := (a.middle.outside:K) - (1-A₀ t)*a.v.outside
    0 ≤ error ∧ error ≤ 2 := by
  have ey := exchange_first (K:=K) ok a.v.y
  have ez := exchange_first (K:=K) ok a.v.z
  have eq := congrArg (fun i : Nat => (i:K)) (middle_counts ok.1 a.v).2
  simp only [Semiring.natCast_add] at eq
  change (a.middle.outside:K) + _ + _ = (a.v.outside:K) at eq
  unfold Floor at *
  have e : (1-A₀ (frac K a.step))*(a.v.outside:K) =
      a.v.outside - ((a.v.y:K)*A₀ (frac K a.step) + a.v.z*A₀ (frac K a.step)) := by
    rw [cast_outside]
    grind
  dsimp only
  rw [e]
  grind

theorem rounding (ok : a.step.Valid) :
    let t := frac K a.step
    let error := (a.next.outside:K) - ((1-t)*a.v.outside+t*a.v.total/2)
    (-1) ≤ error ∧ error ≤ 2 := by
  obtain ⟨ht,ht',_⟩ := frac_spec (K:=K) ok
  obtain ⟨_,_,hb,hb'⟩ := probabilities ht ht'
  obtain ⟨lo,hi⟩ := mid_rounding (K:=K) ok
  have e := exchange_second (K:=K) ok a.middle.x
  have hm : (a.middle.x:K) + a.middle.outside = (a.v.total:K) := by
    rw [← cast_total]
    exact congrArg (fun i : Nat => (i:K)) (middle_counts ok.1 a.v).1
  have hn : (a.next.outside:K) = (a.middle.outside:K) + (second a.step.u a.middle.x).exchange := by
    rw [Turn.next,(finish_counts ok.1 a.middle a.chooseY).2, Semiring.natCast_add]
  let t := frac K a.step
  have ab : (1-A₀ t)*(1-B₀ t) = 1-t := by
    change 0 < t at ht
    change 2*t ≤ 1 at ht'
    unfold A₀ B₀
    grind
  have f : (a.next.outside:K) - ((1-t)*a.v.outside+t*a.v.total/2) =
      (1-B₀ t)*((a.middle.outside:K)-(1-A₀ t)*a.v.outside) +
      ((second a.step.u a.middle.x).exchange - (a.middle.x:K)*B₀ t) := by
    have q : t*(a.v.total:K)/2 = B₀ t * a.v.total := by unfold B₀; grind
    rw [hn,q,← ab,← hm]
    grind
  have nB : 0 ≤ 1-B₀ (frac K a.step) := by grind
  have h₁ := mul_nonneg nB lo
  have h₂ := mul_le_mul_of_nonneg_left hi nB
  unfold Floor at e
  dsimp only
  rw [f]
  unfold t
  grind

theorem step_bounds (L : Log K) (_ht : 0 < t) (ht' : 2*t ≤ 1) :
    t ≤ step L t ∧ step L t ≤ t+2*t^2 := by
  have hp : 0 < 1-t := by grind
  have h := L.upper (1-t) hp
  have r := L.upper (1/(1-t)) (div_pos (by grind) hp)
  rw [L.reciprocal hp,show 1/(1-t)-1 = t/(1-t) by grind] at r
  have s := mul_nonneg (sq_nonneg (a:=t)) (show 0 ≤ 1-2*t by grind)
  have e : t/(1-t) ≤ t+2*t^2 := by
    apply div_le hp
    rw [show (t+2*t^2)*(1-t) = t+t^2*(1-2*t) by grind]
    grind
  unfold step
  grind

def reward (L : Log K) (a : Turn) := (a.earners:K)*step L (frac K a.step)

theorem reward_is_gain (L : Log K) (ok : a.step.Valid) :
    reward L a = (a.earners:K)*gain L (p₂ (frac K a.step)) (B₀ (frac K a.step)) := by
  obtain ⟨ht,ht',_⟩ := frac_spec (K:=K) ok
  rw [reward,(ordinary_gains L ht ht').2.1]

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem reward_flip (L : Log K) (a : Turn) : reward L a.flip = reward L a := by
  rw [reward,reward,(turn_flip a).2.2]
  rfl

theorem reward_lower (L : Log K) (ok : a.step.Valid)
    (fewer : a.middle.outside ≤ 2*a.earners) :
    let t := frac K a.step
    (a.v.outside:K)*t - a.v.total*t^2 ≤ 2*reward L a := by
  obtain ⟨ht,ht',_⟩ := frac_spec (K:=K) ok
  have hs := (step_bounds L ht ht').1
  have ha := (base_le ht ht').1
  have hm := (mid_rounding (K:=K) ok).1
  have hx : (0:K) ≤ a.v.outside := natCast_nonneg
  have he : (0:K) ≤ a.earners := natCast_nonneg
  have h₁ := mul_le_mul_of_nonneg_right (show 1-frac K a.step ≤ 1-A₀ (frac K a.step) by grind) hx
  have h₂ := cast_le (K:=K) fewer
  rw [Semiring.natCast_mul,show ((2:Nat):K) = 2 by grind] at h₂
  have h₃ : (1-frac K a.step)*a.v.outside ≤ 2*(a.earners:K) := by grind
  have h₄ := product_le h₃ hs (by grind) (by grind)
  have h₅ := cast_le (K:=K) (show a.v.outside ≤ a.v.total by unfold Pop.total; omega)
  have h₆ := mul_le_mul_of_nonneg_right h₅ (sq_nonneg (a:=frac K a.step))
  rw [show (1-frac K a.step)*a.v.outside*frac K a.step =
    (a.v.outside:K)*frac K a.step-a.v.outside*(frac K a.step)^2 by grind,
    Semiring.mul_assoc 2] at h₄
  unfold reward
  grind

/-- The end correction is the difference of the actual populations,
not a sum of unsigned local population errors. -/
theorem width_step (L : Log K) (ok : a.step.Valid) (fewer : a.middle.outside ≤ 2*a.earners) :
    let t := frac K a.step
    (a.v.total:K)*step L t/2 ≤
      2*reward L a + ((a.next.outside:K)-a.v.outside) + 1 + 2*a.v.total*t^2 := by
  obtain ⟨ht,ht',_⟩ := frac_spec (K:=K) ok
  have h := mul_le_mul_of_nonneg_left (step_bounds L ht ht').2
    (show (0:K) ≤ a.v.total from natCast_nonneg)
  have lo := (rounding (K:=K) ok).1
  have low := reward_lower L ok fewer
  dsimp only at lo low ⊢
  rw [show (1-frac K a.step)*(a.v.outside:K) =
    (a.v.outside:K)-a.v.outside*frac K a.step by grind,
    show frac K a.step*a.v.total/2 = (a.v.total:K)*frac K a.step/2 by grind] at lo
  rw [Semiring.left_distrib,show (a.v.total:K)*(2*(frac K a.step)^2) =
    2*((a.v.total:K)*(frac K a.step)^2) by grind] at h
  rw [Semiring.mul_assoc 2 (a.v.total:K)]
  grind

def rewards (L : Log K) (l : List Turn) := (l.map (reward L)).sum

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem rewards_flip (L : Log K) (l : List Turn) : rewards L (l.map Turn.flip) = rewards L l := by
  simp [rewards,List.map_map,Function.comp_def,reward_flip]

theorem Run.width (L : Log K) {v w : Pop} {l : List Turn} (h : Run v l w) :
    (v.total:K)*duration L (times K (l.map Turn.step))/2 ≤
      2*rewards L l + ((w.outside:K)-v.outside) + l.length +
      2*(v.total:K)*moment K false (l.map Turn.step) := by
  induction h with
  | nil =>
    simp only [rewards,times,duration,moment,List.map_nil,List.sum_nil,List.length_nil,
      Semiring.natCast_zero]
    grind
  | @cons l a prev ok fewer ih =>
    have h₁ := width_step L ok fewer
    rw [prev.total] at h₁
    let t := frac K a.step
    have dur : duration L (times K ((a::l).map Turn.step)) =
        step L t + duration L (times K (l.map Turn.step)) := rfl
    have sq : moment K false ((a::l).map Turn.step) = t*t+moment K false (l.map Turn.step) := rfl
    have gain : rewards L (a::l) = reward L a + rewards L l := rfl
    rw [dur,sq,gain,List.length_cons,Semiring.natCast_succ,Semiring.left_distrib,
      Semiring.left_distrib _ (t*t),show t*t = t^2 by grind]
    dsimp only [t] at *
    grind


/-- The two mirrored families use actual integer exchange counts.
The left side is nd ln 2/2. The first two summands on the right
are the raw gains of the YZ batches, before the implementation
loss of selecting words and reserving copies. -/
theorem mirrored_width (L : Log K) {n : Nat} (hn : 2 ≤ n) (d : Nat) :
    let s := schedule (level n) n
    let r := 2^level n
    let l := turns d s
    Run (initial d) l (finalPop d s) ∧
    Run (initial d) (l.map Turn.flip) (finalPop d s).flip ∧
    l.length ≤ n*r ∧
    (d:K)*((n:K)*L.ln 2)/2 ≤
      rewards L l + rewards L (l.map Turn.flip) + d + (n:K)*r + 2*(d:K)*(2+(r:K)) := by
  obtain ⟨hpath,_,hsize,hdur,hsq,_⟩ := totals L hn
  obtain ⟨run,hsteps⟩ := generated d hpath
  let l := turns d (schedule (level n) n)
  let r := 2^level n
  have hlen : l.length ≤ n*r := by
    have eq := congrArg List.length hsteps
    rw [List.length_map] at eq
    exact Nat.le_trans (Nat.le_of_eq eq) hsize
  refine ⟨run,run.mirror,hlen,?_⟩
  have h := run.width L
  rw [hsteps,hdur,show (initial d).total = d by simp [initial,Pop.total,Pop.outside],
    show (initial d).outside = 0 from rfl,Semiring.natCast_zero] at h
  have hcount : (finalPop d (schedule (level n) n)).outside ≤ d := by
    have eq := run.total
    simp only [Pop.total,initial,Pop.outside] at eq
    unfold Pop.outside
    omega
  have hm := cast_le (K:=K) hcount
  have ht := cast_le (K:=K) hlen
  rw [Semiring.natCast_mul] at ht
  have he := mul_le_mul_of_nonneg_left hsq (show (0:K) ≤ 2*(d:K) by
    have : (0:K) ≤ d := natCast_nonneg
    grind)
  rw [rewards_flip]
  dsimp only [l,r] at *
  grind

end ThinMatmul.Population
