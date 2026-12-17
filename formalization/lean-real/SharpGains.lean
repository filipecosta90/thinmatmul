import ThinMatmulReal
import ThinMatmul.RunClockPad
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Companion S2.1, divergence at the tilted exchange probabilities

The quadratic remainder in x log(x/y) has coefficient 1/(2z)
when both masses are at least z. Keeping the factor two is essential
for the leading constant in the total loss over the dyadic mesh.
-/
namespace ThinMatmul.SharpGains
open RealScores
noncomputable section
variable {x y z t μ : ℝ}

private theorem log_gap (hz : 0 < z) (lo : z ≤ y) (le : y ≤ x) :
    Real.log x - Real.log y ≤ (x-y)/z := by
  have hy := hz.trans_le lo
  have hx := hy.trans_le le
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  refine h.trans (le_trans ?_ (div_le_div_of_nonneg_left (sub_nonneg.mpr le) hz lo))
  rw [sub_div,div_self hy.ne']

theorem quadratic (hz : 0 < z) (hx : z ≤ x) (hy : z ≤ y) :
    x * Real.log (x/y) ≤ x-y + (x-y)^2/(2*z) := by
  have px := hz.trans_le hx
  have py := hz.trans_le hy
  let g := fun u => u*(Real.log u - Real.log y) - (u-y) - (u-y)^2/(2*z)
  let d := fun u => Real.log u - Real.log y - (u-y)/z
  have deriv (u : ℝ) (p : 0 < u) : HasDerivAt g (d u) u := by
    have h := hasDerivAt_id' u
    have sub := h.sub_const y
    have j := ((h.mul ((Real.hasDerivAt_log p.ne').sub_const (Real.log y))).sub sub).sub
      ((sub.pow 2).div_const (2*z))
    convert j using 1
    dsimp only [d]
    norm_num
    field_simp
    ring
  have mvt (a b : ℝ) (pa : 0 < a) (lt : a < b) :
      ∃ u ∈ Set.Ioo a b, d u * (b-a) = g b-g a := by
    obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope g d lt
      (fun v hv => (deriv v (pa.trans_le hv.1)).continuousAt.continuousWithinAt)
      (fun v hv => deriv v (pa.trans hv.1))
    exact ⟨u,hu,(eq_div_iff (sub_pos.mpr lt).ne').mp e⟩
  have best : g x ≤ g y := by
    rcases lt_trichotomy x y with lt|eq|gt
    · obtain ⟨u,hu,e⟩ := mvt x y px lt
      have pos : 0 ≤ d u := by
        dsimp only [d]
        rw [← neg_sub y u,neg_div]
        linarith [log_gap hz (hx.trans hu.1.le) hu.2.le]
      exact sub_nonneg.mp (e ▸ mul_nonneg pos (sub_pos.mpr lt).le)
    · rw [eq]
    · obtain ⟨u,hu,e⟩ := mvt y x py gt
      have neg : d u ≤ 0 := sub_nonpos.mpr (log_gap hz hy hu.1.le)
      exact sub_nonpos.mp (e ▸ mul_nonpos_of_nonpos_of_nonneg neg (sub_pos.mpr gt).le)
  rw [Real.log_div px.ne' py.ne']
  have e : g y = 0 := by simp [g]
  rw [e] at best
  unfold g at best
  linarith


/-- Both moves obey the same bound after replacing the denominator
of the quadratic remainder by the smallest possible mass. -/
theorem binary (ht : 0 < t) (small : 2*t ≤ 1) (hm : 0 ≤ μ) (narrow : μ ≤ 1/16)
    (lo : (1/2-μ)*t ≤ x) (hi : x ≤ t) (ref : t/2 ≤ y) (top : y ≤ t)
    (diff : |x-y| ≤ μ*t*(1+t/12)) :
    (1-x)*Real.log ((1-x)/(1-y)) + x*Real.log (x/y) ≤
      μ^2*t*((1+t/12)^2*(1+t+(7/3)*μ)) := by
  have z : 0 < t/(2*(1+(7/3)*μ)) := by positivity
  have den : t/(2*(1+(7/3)*μ)) ≤ (1/2-μ)*t := by
    rw [div_le_iff₀ (by positivity)]
    have e : 1 ≤ (1/2-μ)*(2*(1+(7/3)*μ)) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right e ht.le]
  have h := quadratic z (den.trans lo) (den.trans (show (1/2-μ)*t ≤ y by nlinarith))
  have g := quadratic (by norm_num : (0:ℝ) < 1/2)
    (show 1/2 ≤ 1-x by linarith) (show 1/2 ≤ 1-y by linarith)
  have d : (x-y)^2 ≤ (μ*t*(1+t/12))^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) diff 2
  calc
    _ ≤ _ := add_le_add g h
    _ = (x-y)^2 * ((1+t+(7/3)*μ)/t) := by field_simp; ring
    _ ≤ (μ*t*(1+t/12))^2 * ((1+t+(7/3)*μ)/t) :=
      mul_le_mul_of_nonneg_right d (by positivity)
    _ = _ := by field_simp

def first (μ t : ℝ) :=
  Gains.divergence logarithm (Gains.p₁ t) (Gains.A t (1/2+μ)) (Gains.A₀ t)
def second (μ t : ℝ) :=
  Gains.divergence logarithm (Gains.p₂ t) (Gains.B t (1/2+μ)) (Gains.B₀ t)
def limit (μ t : ℝ) := μ^2*t*((1+t/12)^2*(1+t+(7/3)*μ))

def kl (x y : ℝ) := (1-x)*Real.log ((1-x)/(1-y)) + x*Real.log (x/y)

theorem first_eq (μ : ℝ) (ht : 0 < t) (small : 2*t ≤ 1) :
    first μ t = kl (Gains.A t (1/2+μ)) (Gains.A₀ t) :=
  Gains.binary_divergence logarithm (Gains.parents ht small).1
    (Gains.probabilities ht small).2.1 _

theorem second_eq (μ : ℝ) (ht : 0 < t) (small : 2*t ≤ 1) :
    second μ t = kl (Gains.B t (1/2+μ)) (Gains.B₀ t) :=
  Gains.binary_divergence logarithm (Gains.parents ht small).2
    (Gains.probabilities ht small).2.2.2 _

theorem two_moves (ht : 0 < t) (small : 2*t ≤ 1) (hm : 0 ≤ μ) (narrow : μ ≤ 1/16) :
    (0 ≤ first μ t ∧ first μ t ≤ limit μ t) ∧
    (0 ≤ second μ t ∧ second μ t ≤ limit μ t) := by
  have hf : 0 < 1/2+μ := by linarith
  have hf' : 1/2+μ < 1 := by linarith
  obtain ⟨p,q⟩ := Gains.parents ht small
  obtain ⟨x₀,x₁,y₀,y₁⟩ := Gains.probabilities ht small
  obtain ⟨a₀,a₁,b₀,b₁⟩ := Gains.tilted ht small hf hf'
  obtain ⟨x,y⟩ := Gains.base_le ht small
  obtain ⟨da,db⟩ := Gains.tilt_diff ht small hf hf'
  have base : t/2 ≤ Gains.A₀ t := by
    unfold Gains.A₀
    have den : 0 < 2-t := by linarith
    rw [le_div_iff₀ den]
    nlinarith
  have ad : Gains.A t (1/2+μ)-Gains.A₀ t =
      -(μ*(2*Gains.A₀ t)*(1-Gains.A t (1/2+μ))) := by rw [da]; ring
  have growth : 0 ≤ μ*(2*Gains.A₀ t)*(1-Gains.A t (1/2+μ)) :=
    mul_nonneg (by positivity) (by linarith)
  have low : (1/2-μ)*t ≤ Gains.A t (1/2+μ) := by
    have h : 0 < 1-(1/2+μ)*t := by nlinarith
    rw [Gains.A,le_div_iff₀ h,show 1-(1/2+μ) = 1/2-μ by ring]
    exact mul_le_of_le_one_right (mul_nonneg (by linarith) ht.le) (by nlinarith)
  refine ⟨⟨(Gains.divergence_bounds logarithm p a₀ a₁ x₀ x₁).1,?_⟩,
    ⟨(Gains.divergence_bounds logarithm q b₀ b₁ y₀ y₁).1,?_⟩⟩
  · rw [first,Gains.binary_divergence logarithm p x₁]
    apply binary ht small hm narrow low (by linarith) base x
    · rw [ad,abs_neg,abs_of_nonneg growth]
      rw [mul_assoc μ,mul_assoc μ]
      apply mul_le_mul_of_nonneg_left _ hm
      rw [Gains.A₀,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
      have e : 7/16*t ≤ Gains.A t (1/2+μ) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left e ht.le,
        mul_nonneg (sq_nonneg t) (show 0 ≤ 1/2-t by linarith)]
  · rw [second,Gains.binary_divergence logarithm q y₁]
    apply binary ht small hm narrow _ _ (le_refl _) y
    · rw [Gains.B₀] at db
      rw [db,show (2*(1/2+μ)-1)*(t/2) = μ*t by ring,abs_of_nonneg (by positivity)]
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    · unfold Gains.B; nlinarith
    · unfold Gains.B; nlinarith

private theorem linearize (ht : 0 < t) (small : 2*t ≤ 1) (hm : 0 ≤ μ) (narrow : μ ≤ 1/16) :
    (1+t)*(1+t/12)^2*(1+t+(7/3)*μ) ≤ 1+(13/4)*t+(7/3)*μ := by
  have sq : (1+t/12)^2 ≤ 1+t/5 := by nlinarith
  have cube : (1+t)*(1+t/12)^2 ≤ 1+13*t/10 := by
    nlinarith [mul_le_mul_of_nonneg_left sq (show 0 ≤ 1+t by linarith)]
  refine (mul_le_mul_of_nonneg_right cube (by positivity : 0 ≤ 1+t+(7/3)*μ)).trans ?_
  nlinarith

theorem pair (ht : 0 < t) (small : 2*t ≤ 1) (hm : 0 ≤ μ) (narrow : μ ≤ 1/16)
    {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (counts : a+b ≤ d*(1+t)) :
    a*first μ t + b*second μ t ≤
      d*μ^2*((1+(7/3)*μ)*Gains.step logarithm t+(13/4)*(t*t)) := by
  obtain ⟨f,g⟩ := two_moves ht small hm narrow
  have step : t ≤ Gains.step logarithm t := by
    change t ≤ -Real.log (1-t)
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1-t by linarith)]
  calc
    _ ≤ a*limit μ t+b*limit μ t := add_le_add (mul_le_mul_of_nonneg_left f.2 ha)
      (mul_le_mul_of_nonneg_left g.2 hb)
    _ ≤ d*(1+t)*limit μ t := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right counts (f.1.trans f.2)
    _ = d*μ^2*t*((1+t)*(1+t/12)^2*(1+t+(7/3)*μ)) := by unfold limit; ring
    _ ≤ d*μ^2*t*(1+(13/4)*t+(7/3)*μ) :=
      mul_le_mul_of_nonneg_left (linearize ht small hm narrow) (by positivity)
    _ = d*μ^2*((1+(7/3)*μ)*t+(13/4)*(t*t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left step (by positivity)) _) (by positivity)

open ThinMatmul.Dyadic (Pair frac)
open PackedHistory (Batch History)
open RunClock (Config Counts State Rule)
variable {s n M : ℕ} {c : Counts}

def reads (l : List Batch) : ℕ :=
  (l.map fun b => if b.held = 0 then 0 else b.s).sum

theorem turn_count (a : Config) (hn : 4 ≤ a.n) (hm : a.M^2 ≤ a.n)
    (w : State s c) (q : Pair) (hq : q.Valid) :
    let f := a.rule q false
    let g := a.rule q true
    let d := (f.step c).turn
    q.u * (reads [f.Y c,f.Z c]+reads [g.Y d,g.Z d]) ≤ q.u*s+s := by
  have count := w.perm.length_eq
  rw [List.length_append,List.length_append,w.lx,w.ly,w.lz,List.length_finRange] at count
  have low (m : Nat) : q.u * (a.rule q false).number m ≤ m := by
    rw [a.rounded q hn hm hq]
    exact (PackedPool.rounded_rate hq.1 (PackedPool.freq_bound hn hm) (by omega) m).1
  have e : reads [(a.rule q false).Y c,(a.rule q false).Z c] = c.y+c.z := by
    cases side : a.chooseZ q <;> simp [reads,Rule.Y,Rule.Z,Config.rule,side]
  have d (v : Counts) : reads [(a.rule q true).Y v,(a.rule q true).Z v] = v.y := by
    cases side : a.chooseZ q <;> simp [reads,Rule.Y,Rule.Z,Config.rule,side]
  dsimp only
  rw [e,d,Counts.turn,Rule.step]
  dsimp only
  rw [← add_assoc,show c.y+c.z+c.x = s by omega,Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add (low c.y) (low c.z)) (by omega)) _

theorem read_count (a : Config) (hn : 4 ≤ a.n) (hm : a.M^2 ≤ a.n)
    (ps : List Pair) (w : State s c) (v : History (a.batches ps c)) (q : Pair)
    (hq : q.Valid) :
    q.u * (reads (a.logs ps w v q false).batches + reads (a.logs ps w v q true).batches)
      ≤ q.u*s + s := by
  induction ps generalizing c with
  | nil => simp [Config.logs,RunClock.empty,reads]
  | cons p ps ih =>
    obtain ⟨i,j,r,t,v⟩ := v
    by_cases he : q = p
    · subst p
      simp only [Config.logs,ite_true, Bool.false_eq_true,ite_false]
      exact turn_count a hn hm (w.side (a.chooseZ q)) q hq
    · simp only [Config.logs,he,ite_false]
      exact ih _ v

def charge (μ : ℝ) (P : PackedPool.Plan) (q : Pair) :=
  (reads (P q false):ℝ) * first μ (frac ℝ q) +
    (reads (P q true):ℝ) * second μ (frac ℝ q)

def total (μ : ℝ) (P : PackedPool.Plan) (ps : List Pair) :=
  (ps.map (charge μ P)).sum

theorem total_nonneg (hm : 0 ≤ μ) (narrow : μ ≤ 1/16) (P : PackedPool.Plan)
    (ps : List Pair) (valid : ∀ q ∈ ps, q.Valid) : 0 ≤ total μ P ps := by
  induction ps with
  | nil => simp [total]
  | cons q ps ih =>
    obtain ⟨ht,small,_⟩ := Dyadic.frac_spec (K := ℝ) (valid q List.mem_cons_self)
    obtain ⟨⟨f,_⟩,⟨g,_⟩⟩ := two_moves ht small hm narrow
    exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) f)
      (mul_nonneg (Nat.cast_nonneg _) g)) (ih (fun x hx => valid x (List.mem_cons_of_mem q hx)))

theorem total_zero (P : PackedPool.Plan) (ps : List Pair) (valid : ∀ q ∈ ps, q.Valid) :
    total 0 P ps = 0 := by
  induction ps with
  | nil => simp [total]
  | cons q ps ih =>
    obtain ⟨ht,small,_⟩ := Dyadic.frac_spec (K := ℝ) (valid q List.mem_cons_self)
    obtain ⟨f,g⟩ := two_moves ht small (le_refl 0) (by norm_num)
    have left := le_antisymm (show first 0 (frac ℝ q) ≤ 0 by simpa [limit] using f.2) f.1
    have right := le_antisymm (show second 0 (frac ℝ q) ≤ 0 by simpa [limit] using g.2) g.1
    have h := ih (fun x hx => valid x (List.mem_cons_of_mem q hx))
    simp [total,charge,left,right] at h ⊢
    exact h

def within (s : ℕ) (P : PackedPool.Plan) :=
  ∀ q, q.Valid → q.u * (reads (P q false)+reads (P q true)) ≤ q.u*s+s

theorem bound (hm : 0 ≤ μ) (narrow : μ ≤ 1/16)
    (P : PackedPool.Plan) (ok : within s P) (q : Pair) (hq : q.Valid) :
    charge μ P q ≤ (s:ℝ)*μ^2*((1+(7/3)*μ)*Gains.step logarithm (frac ℝ q) +
      (13/4)*(frac ℝ q*frac ℝ q)) := by
  obtain ⟨ht,small,times⟩ := Dyadic.frac_spec (K := ℝ) hq
  apply pair ht small hm narrow (by positivity) (by positivity) (by positivity)
  have h : (q.u:ℝ) * ((reads (P q false):ℝ)+reads (P q true)) ≤ q.u*(s:ℝ)+s := by
    exact_mod_cast ok q hq
  have e := mul_le_mul_of_nonneg_left h ht.le
  rw [← mul_assoc,times,one_mul,mul_add,← mul_assoc,times,one_mul] at e
  linarith

theorem sum_bound (hm : 0 ≤ μ) (narrow : μ ≤ 1/16)
    (P : PackedPool.Plan) (ok : within s P) (ps : List Pair) (valid : ∀ q ∈ ps, q.Valid) :
    total μ P ps ≤ (s:ℝ)*μ^2*((1+(7/3)*μ)*Gains.duration logarithm (Dyadic.times ℝ ps) +
      (13/4)*Dyadic.moment ℝ false ps) := by
  induction ps with
  | nil => simp [total,Gains.duration,Dyadic.times,Dyadic.moment]
  | cons q ps ih =>
    have tail := ih (fun x hx => valid x (List.mem_cons_of_mem q hx))
    have head := bound hm narrow P ok q (valid q List.mem_cons_self)
    simp only [total,Gains.duration,Dyadic.times,Dyadic.moment,List.map_cons,List.sum_cons,
      Dyadic.weight,Bool.false_eq_true,ite_false] at *
    linarith

private theorem rescale {n m r d : ℝ} (hn : 256 ≤ n) (hm : 0 ≤ m)
    (small : m^2 ≤ n) (hr : r^2 ≤ 4*n) (hd : 0 ≤ d) :
    d * (m/n)^2 * ((1+(7/3)*(m/n))*(n*Real.log 2)+(13/4)*(2+r)) ≤
      d/n * (m^2*Real.log 2 + 9*m) := by
  have hn' : 0 < n := by linarith
  have ln2 : Real.log 2 ≤ 5/6 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)/(3/2) by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at h
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 3/2 by norm_num)]
  have mr : m*r ≤ 2*n := by nlinarith [sq_nonneg (2*m-r)]
  have m₁ : 16*m ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_left small hn'.le,
      mul_le_mul_of_nonneg_right hn (sq_nonneg m)]
  have h : (7/3)*m^2*Real.log 2 + (13/4)*m*(2+r) ≤ 9*n := by
    nlinarith [mul_le_mul_of_nonneg_left ln2 (sq_nonneg m)]
  rw [div_mul_eq_mul_div,← mul_div_assoc]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hd hm)]

theorem mesh_loss (hn : 257 ≤ n) (hm : M^2 ≤ n) (P : PackedPool.Plan) (ok : within s P) :
    total (M/(n:ℝ)) P (Dyadic.schedule (Dyadic.level n) n) ≤
      (s:ℝ)/n * ((M:ℝ)^2*Real.log 2 + 9*M) := by
  have big : 256 ≤ (n:ℝ) := by exact_mod_cast (show 256 ≤ n by omega)
  have narrow : (M:ℝ)^2 ≤ n := by exact_mod_cast hm
  have pos : 0 < (n:ℝ) := by linarith
  have ratio : (M:ℝ)/n ≤ 1/16 := by
    rw [div_le_iff₀ pos]
    nlinarith
  obtain ⟨path,_,_,duration,squares,_⟩ :=
    Dyadic.totals logarithm (show 2 ≤ n by omega)
  have h := sum_bound (by positivity) ratio P ok _ path.valid
  rw [duration] at h
  refine h.trans ((mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left squares (by norm_num))) (by positivity)).trans ?_)
  apply rescale big (by positivity) narrow _ (by positivity)
  exact_mod_cast (Dyadic.level_bounds (show 2 ≤ n by omega)).2.le

/-- The coefficient of M² is exactly ln 2. This estimate uses the
actual ranks and the rounded counts of every batch of the run. -/
theorem run_loss (a : Config) (hn : 257 ≤ a.n) (hm : a.M^2 ≤ a.n)
    (s : ℕ) (v : History (a.run s)) :
    total (a.M/(a.n:ℝ)) (a.runTrace hn hm s v).plan
      (Dyadic.schedule (Dyadic.level a.n) a.n) ≤
      (s:ℝ)/a.n * ((a.M:ℝ)^2*Real.log 2 + 9*a.M) := by
  apply mesh_loss hn hm
  intro q hq
  exact read_count a (by omega) hm a.route (RunClock.start s) v q hq

open ReaderPolicy.DyadicBlock (itinerary bandList)

theorem itinerary_eq (b n : ℕ) : itinerary b 0 n = (Dyadic.schedule b n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold itinerary bandList at *
    rw [List.range'_1_concat,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.flatMap_cons,ih,Dyadic.schedule,List.reverse_append,Nat.zero_add]
    rfl

def cost (a : Config) (hn : 257 ≤ a.n) (hm : a.M^2 ≤ a.n) (s : ℕ)
    (v : History (a.run s)) :=
  total (a.M/(a.n:ℝ)) (a.runTrace hn hm s v).plan a.route

theorem ranked_loss (a : Config) (hn : 257 ≤ a.n) (hm : a.M^2 ≤ a.n)
    (s : ℕ) (v : History (a.run s)) :
    cost a hn hm s v ≤ (s:ℝ)/a.n * ((a.M:ℝ)^2*Real.log 2 + 9*a.M) := by
  rw [cost,Config.route,itinerary_eq,total,List.map_reverse,List.sum_reverse]
  exact run_loss a hn hm s v

/-- The three runs can choose their ranks independently, even when two
sizes coincide. Their sizes add to exactly twice the number of digits. -/
theorem three_runs (a : Config) (hn : 257 ≤ a.n) (hm : a.M^2 ≤ a.n)
    {d : ℕ} (hd : a.n ≤ d)
    (x : History (a.run (SingleRun.first a.n d)))
    (y : History (a.run (SingleRun.second a.n d)))
    (z : History (a.run (SingleRun.last a.n d))) :
    cost a hn hm _ x + cost a hn hm _ y + cost a hn hm _ z ≤
      (2*(d:ℝ))/a.n * ((a.M:ℝ)^2*Real.log 2 + 9*a.M) := by
  have count : (SingleRun.first a.n d:ℝ)+SingleRun.second a.n d+SingleRun.last a.n d =
      2*(d:ℝ) := by exact_mod_cast (SingleRun.partition (by omega : 8 ≤ a.n) hd).total
  refine (add_le_add (add_le_add (ranked_loss a hn hm _ x) (ranked_loss a hn hm _ y))
    (ranked_loss a hn hm _ z)).trans ?_
  rw [← add_mul,← add_mul,← add_div,← add_div,count]

end
end ThinMatmul.SharpGains
