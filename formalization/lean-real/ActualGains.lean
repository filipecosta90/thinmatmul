import SharpGains

/-!
# All three gains for the rounded, zero-tilt runs

The same map from dyadic pairs to moves works for every number of
roots. Only the unchosen leg after the first move is needed for the
three scores. Its mass contributes to the mixed gain, the unchosen
long side gets that same amount, and the chosen side gets the rest.
-/
namespace ThinMatmul.ActualGains
open RunClock RealScores
open ThinMatmul.Dyadic (Pair frac)
open Gains (bit step)
noncomputable section
variable {n s : ℕ} {p : Pair} {z : Pair → Bool}
abbrev cfg (n : ℕ) (z : Pair → Bool) : Config := ⟨n,0,z⟩
abbrev time (p : Pair) := frac ℝ p
abbrev score (p : Pair) := step logarithm (time p)

def coord (c : Counts) (i : Bool) := if i then c.z else c.y

def mid (n : ℕ) (z : Pair → Bool) (p : Pair) (c : Counts) :=
  ((cfg n z).rule p false).step c

private theorem division (m b : ℕ) (h : 0 < b) :
    |(↑(m/b) : ℝ) - (m:ℝ) * (1/b)| ≤ 1 := by
  have l : (↑(m/b):ℝ)*b ≤ m := by exact_mod_cast Nat.div_mul_le_self m b
  have u : (m:ℝ) < ((↑(m/b):ℝ)+1)*b := by
    have u := Nat.mod_add_div m b
    rw [Nat.mul_comm b] at u
    exact_mod_cast (show m < (m/b+1)*b by rw [Nat.succ_mul]; have := Nat.mod_lt m h; omega)
  rw [← mul_div_assoc,mul_one,abs_le]
  have hb : (0:ℝ) < b := by positivity
  constructor
  · have := (div_lt_iff₀ hb).mpr u
    linarith
  · have := (le_div_iff₀ hb).mpr l
    linarith

theorem rate (hn : 4 ≤ n) (hp : p.Valid) (j : Bool) (m : ℕ) :
    |(((cfg n z).rule p j).number m:ℝ) - m *
      (if j then time p / 2 else time p / (2 - time p))| ≤ 1 := by
  rw [Config.rounded (cfg n z) p hn (by simp) hp]
  have h := hp.1
  have pos : (2:ℝ) ≤ p.u := by exact_mod_cast h
  have hn' : 0 < n := by omega
  cases j
  · simp only [Config.raw,ite_false,Bool.false_eq_true,mul_zero,add_zero,
      two_mul,Nat.add_sub_cancel]
    rw [show (n+n)*p.u-n = n*(2*p.u-1) by rw [Nat.mul_sub, Nat.mul_one,← Nat.mul_assoc, Nat.mul_two],
      Nat.mul_comm m,Nat.mul_div_mul_left _ _ hn']
    convert division m (2*p.u-1) (by omega) using 3
    simp only [time,frac,Nat.cast_sub (show 1 ≤ 2*p.u by omega),Nat.cast_mul,Nat.cast_one,
      Nat.cast_ofNat]
    field_simp
  · simp only [Config.raw,ite_true,mul_zero,add_zero]
    rw [show 2*n*p.u = n*(2*p.u) by ring,Nat.mul_comm m,Nat.mul_div_mul_left _ _ hn']
    convert division m (2*p.u) (by omega) using 3
    simp [time,frac,div_eq_mul_inv,mul_comm]


def total (c : Counts) := c.x+c.y+c.z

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
    total ((cfg n z).advance p c) = total c := by
  simp only [Config.advance,Config.next,turn,side,conserve]

private theorem first (hn : 4 ≤ n) (hp : p.Valid) (c : Counts) (j : Bool) :
    |(coord (mid n z p c) j:ℝ) - (coord c j:ℝ)*(1 - time p / (2 - time p))| ≤ 1 := by
  let f := (cfg n z).rule p false
  have eq : coord (mid n z p c) j = coord c j - f.number (coord c j) := by
    cases j <;> rfl
  rw [eq,Nat.cast_sub (f.fit _),abs_le]
  have h := abs_le.mp (rate (z := z) hn hp false (coord c j))
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  dsimp only [f]
  constructor <;> linarith

private theorem second (hn : 4 ≤ n) (hp : p.Valid) (c : Counts) (j : Bool) :
    |(coord ((cfg n z).advance p c) j:ℝ) -
      ((coord (mid n z p c) j:ℝ)*(1-time p/2) + total c*(time p/2)*bit ℝ (z p) j)| ≤ 2 := by
  let g := (cfg n z).rule p true
  let m := mid n z p c
  have r (b : ℕ) : |(g.number b:ℝ)-b*(time p/2)| ≤ 1 := rate hn hp true b
  have a := abs_le.mp (r m.x)
  have b := abs_le.mp (r m.y)
  have d := abs_le.mp (r m.z)
  have e : total c = total m := (conserve _ _).symm
  have eq : (cfg n z).advance p c = (g.step (m.side (z p)).turn).turn.side (z p) := by
    unfold Config.advance Config.next
    change (g.step (((cfg n z).rule p false).step (c.side (z p))).turn).turn.side (z p) = _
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


abbrev law (_ : Bool) : ℝ := 1/2

def diff (c : Counts) (v : Bool → ℝ) (j : Bool) : ℝ :=
  |(coord c j:ℝ) - total c / (2:ℝ)*v j|

private theorem track (hn : 4 ≤ n) (hp : p.Valid) (c : Counts) (j : Bool)
    (v : Bool → ℝ) (ht : 0 < time p) (hu : 2*time p ≤ 1) :
    diff ((cfg n z).advance p c) (fun k => Gains.update (time p) (Gains.bit ℝ (z p) k) (v k)) j
      ≤ (1-time p)*diff c v j + 3 := by
  have a := abs_le.mp (first (z := z) hn hp c j)
  have b := abs_le.mp (second (z := z) hn hp c j)
  have m : 0 ≤ 1-time p/2 := by linarith
  have e : (coord c j:ℝ) * (1 - time p / (2 - time p)) * (1 - time p / 2) =
      coord c j * (1-time p) := by
    have pos : 0 < 2-time p := by linarith
    field_simp
    ring
  have d := abs_le.mp (le_refl (diff c v j))
  simp only [diff,advance_total,Gains.update,abs_le]
  unfold diff at d
  have l := mul_le_mul_of_nonneg_left d.1 (show 0 ≤ 1-time p by linarith)
  have u := mul_le_mul_of_nonneg_left d.2 (show 0 ≤ 1-time p by linarith)
  constructor <;> linarith [mul_le_mul_of_nonneg_right a.1 m,mul_le_mul_of_nonneg_right a.2 m]

private theorem accuracy {t : ℝ} (ht : 0 < t) (hu : 2*t ≤ 1) (hf : Gains.Fine t) :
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


def mix (n : ℕ) (z : Pair → Bool) (p : Pair) (c : Counts) : ℝ :=
  score p * coord (mid n z p c) (!(z p))

def debt (c : Counts) (v : Bool → ℝ) := diff c v false + diff c v true

theorem debt_nonneg (c : Counts) (v : Bool → ℝ) : 0 ≤ debt c v :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

private theorem mix_error (hn : 4 ≤ n) (hp : p.Valid) (c : Counts)
    (v : Bool → ℝ) (ht : 0 < time p) (hu : 2*time p ≤ 1) (hf : Gains.Fine (time p)) :
    |mix n z p c - total c / (2:ℝ)*time p*v (!(z p))| ≤
      1 + 5*total c*(time p)^3 + time p*debt c v := by
  let j := !(z p)
  have b : diff c v j ≤ debt c v := by
    unfold debt
    cases j
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  have r : (coord c j:ℝ) ≤ total c := by
    exact_mod_cast (show coord c j ≤ total c by unfold total coord; split <;> omega)
  obtain ⟨f,g⟩ := accuracy ht hu hf
  have l := mul_le_mul f (first (z := z) hn hp c j) (abs_nonneg _) (by positivity)
  have k := mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α := ℝ) (coord c j))
  have e := mul_le_mul_of_nonneg_left b ht.le
  rw [← abs_mul] at l
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (coord c j))] at k
  rw [← abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (coord c j))] at k
  have h := mul_le_mul_of_nonneg_left r (show 0 ≤ 5*(time p)^3 by positivity)
  change |step logarithm (time p)*coord (mid n z p c) j - total c / (2:ℝ)*time p*v j| ≤ _
  have w := abs_le.mp b
  rw [abs_le]
  constructor <;> linarith [abs_le.mp l,abs_le.mp k,mul_le_mul_of_nonneg_left w.1 ht.le,
    mul_le_mul_of_nonneg_left w.2 ht.le]

/-- none denotes YZ. The two other scores are XY and XZ. -/
def earn (n : ℕ) (z : Pair → Bool) (p : Pair) (c : Counts) : Option Bool → ℝ
  | none => mix n z p c
  | some j => if z p = j then total c * score p - mix n z p c else mix n z p c

structure Account where
  count : Counts
  gain : Option Bool → ℝ

def visit (n : ℕ) (z : Pair → Bool) (p : Pair) (a : Account) : Account :=
  ⟨(cfg n z).advance p a.count,fun i => a.gain i + earn n z p a.count i⟩

/-- Dyadic.schedule stores the last visit at the head. -/
def actual (n s : ℕ) (z : Pair → Bool) (ps : List Pair) :=
  ps.foldr (visit n z) (⟨⟨s,0,0⟩,fun _ => 0⟩ : Account)

def choices (z : Pair → Bool) (ps : List Pair) := ps.map (fun p => (time p,z p))

abbrev ideal (z : Pair → Bool) (ps : List Pair) := Gains.evaluate logarithm law (choices z ps)

def expected (s : ℕ) (a : Gains.State Bool ℝ) : Option Bool → ℝ
  | none => s / (2:ℝ) * a.b false true
  | some j => s * a.g j - s / (2:ℝ) * (a.v j - 1/2)

def Good (a : Gains.State Bool ℝ) : Prop :=
  a.v false + a.v true = 1 ∧ 0 ≤ a.v false ∧ 0 ≤ a.v true

theorem good_next {a : Gains.State Bool ℝ} (h : Good a) {t : ℝ} (ht : 0 < t)
    (hu : 2*t ≤ 1) (i : Bool) : Good (Gains.next logarithm law a t i) := by
  have f := mul_nonneg (show 0 ≤ 1-t by linarith) h.2.1
  have g := mul_nonneg (show 0 ≤ 1-t by linarith) h.2.2
  have e := congrArg (fun x => (1-t)*x) h.1
  cases i <;> simp [Good,Gains.next,Gains.update,Gains.bit] <;> constructor <;>
    first | linarith | constructor <;> linarith

private theorem inc {a : Gains.State Bool ℝ} (h : Good a) {c : Counts}
    (e : total c = s) (i : Option Bool) :
    |earn n z p c i - (expected s (Gains.next logarithm law a (time p) (z p)) i -
      expected s a i)| = |mix n z p c - total c / (2:ℝ)*time p*a.v (!(z p))| := by
  cases i with
  | none =>
    simp only [earn,expected,Gains.next,e]
    congr 1
    cases z p <;> simp [Gains.bit] <;> ring
  | some j =>
    simp only [earn,expected,Gains.next,Gains.update,e]
    have w := h.1
    cases j <;> cases z p <;> simp [Gains.bit,score] <;>
      first | (congr 1; ring1) | (rw [← abs_neg (mix n z p c - _)]; congr 1; linarith [congrArg (fun x => (s:ℝ)*time p*x) w])


/-- Telescoping the distance to the balanced trajectory pays for
rounding at most seven times per visit, independently of population. -/
theorem simulate (hn : 4 ≤ n) (s : ℕ) (z : Pair → Bool) (ps : List Pair)
    (valid : ∀ p ∈ ps, p.Valid) (mesh : Gains.Mesh (Dyadic.times ℝ ps)) :
    let a := actual n s z ps
    let b := ideal z ps
    total a.count = s ∧ Good b ∧
    ∀ i, |a.gain i - expected s b i| + debt a.count b.v ≤
      s / (2:ℝ) + 7*ps.length + 5*s*Gains.cubes (Dyadic.times ℝ ps) := by
  induction ps with
  | nil =>
    refine ⟨rfl,by norm_num [ideal,choices,Gains.evaluate,Gains.initial,Good,law],?_⟩
    intro i
    cases i <;> simp [actual,ideal,choices,Gains.evaluate,Gains.initial,expected,
      debt,diff,total,coord,Gains.cubes,Dyadic.times,law] <;>
      rw [abs_of_nonneg (by positivity)] <;> linarith
  | cons p ps ih =>
    cases mesh with
    | cons h ht hu hf _ =>
      obtain ⟨e,g,b⟩ := ih (fun q hq => valid q (List.mem_cons_of_mem p hq)) h
      let a := actual n s z ps
      let x := ideal z ps
      let y := Gains.next logarithm law x (time p) (z p)
      have hp := valid p List.mem_cons_self
      have d : debt ((cfg n z).advance p a.count) y.v ≤
          (1-time p)*debt a.count x.v + 6 := by
        unfold debt
        dsimp only [y,Gains.next]
        linarith only [track (z := z) hn hp a.count false x.v ht hu,
          track (z := z) hn hp a.count true x.v ht hu]
      refine ⟨(advance_total _ _).trans e,good_next g ht hu _,?_⟩
      intro i
      have l := mix_error (z := z) hn hp a.count x.v ht hu hf
      rw [← inc (n := n) g e i,e] at l
      have v : |a.gain i + earn n z p a.count i - expected s y i| ≤
          |a.gain i - expected s x i| + |earn n z p a.count i -
            (expected s y i - expected s x i)| := by
        rw [show a.gain i + earn n z p a.count i - expected s y i =
            a.gain i - expected s x i + (earn n z p a.count i -
              (expected s y i - expected s x i)) by ring]
        exact abs_add_le _ _
      change |a.gain i + earn n z p a.count i - expected s y i| +
        debt ((cfg n z).advance p a.count) y.v ≤ _
      rw [List.length_cons,Nat.cast_add,Nat.cast_one,show
        Gains.cubes (Dyadic.times ℝ (p::ps)) = (time p)^3 +
        Gains.cubes (Dyadic.times ℝ ps) by simp [Gains.cubes,Dyadic.times,time]]
      linarith only [v,d,l,b i]


private theorem make (ps : List Pair) (xs : List (ℝ × Bool)) (nd : ps.Nodup)
    (h : xs.map Prod.fst = Dyadic.times ℝ ps) : ∃ z, choices z ps = xs := by
  induction ps generalizing xs with
  | nil =>
    obtain rfl := List.map_eq_nil_iff.mp h
    exact ⟨fun _ => false,rfl⟩
  | cons p ps ih =>
    cases xs with
    | nil => simp [Dyadic.times] at h
    | cons ti xs =>
      obtain ⟨t,i⟩ := ti
      obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
      simp only [List.map_cons,Dyadic.times,List.cons.injEq] at h
      obtain ⟨z,rfl⟩ := ih xs nd h.2
      refine ⟨fun q => if q = p then i else z q,?_⟩
      simp only [choices,List.map_cons,↓reduceIte,h.1]
      congr 1
      apply List.map_congr_left
      intro q hq
      have : q ≠ p := by rintro rfl; contradiction
      simp [this]

def pairs (n : ℕ) := Dyadic.schedule (Dyadic.level n) n

private theorem nd (n : ℕ) : (pairs n).Nodup := by
  have eq := RunClock.no_repeat (Dyadic.level n) 0 n
  rw [SharpGains.itinerary_eq,List.nodup_reverse] at eq
  exact eq

private theorem equal : Gains.Law [false,true] law := by
  refine ⟨.inl rfl,by simp,by intro i; cases i <;> simp,?_,?_⟩
  · norm_num [Gains.mass,law]
  · intro i; norm_num [law]

def target (n s : ℕ) (i : Option Bool) :=
  s * ((n:ℝ)*Real.log 2) / (if i = none then 4 else 2)

def near (n s : ℕ) (z : Pair → Bool) : Prop :=
  ∀ i, |(actual n s z (pairs n)).gain i - target n s i| ≤
    2000*((s:ℝ)+n*Population.r n)


/-- One set of moves for the entire mesh, uniform in the number of
roots. This allows a simultaneous choice for all three runs. -/
theorem balanced (hn : 4 ≤ n) : ∃ z, ∀ s, near n s z := by
  obtain ⟨path,mesh,len,dur,_,cube⟩ :=
    Dyadic.totals logarithm (show 2 ≤ n by omega)
  obtain ⟨xs,r,f,g⟩ := Gains.balancing logarithm equal mesh
  obtain ⟨z,rfl⟩ := make _ xs (nd n) r
  refine ⟨z,fun s i => ?_⟩
  obtain ⟨_,good,h⟩ := simulate hn s z (pairs n) path.valid mesh
  let a := actual n s z (pairs n)
  let b := ideal z (pairs n)
  have hs := Nat.cast_nonneg (α := ℝ) s
  have hr := Nat.cast_nonneg (α := ℝ) (Population.r n)
  have length : ((pairs n).length:ℝ) ≤ n * (Population.r n:ℝ) := by exact_mod_cast len
  have cu : Gains.cubes (Dyadic.times ℝ (pairs n)) ≤ 3 := cube
  have sim : |a.gain i - expected s b i| ≤ 16*s + 7*n*Population.r n := by
    have c := mul_le_mul_of_nonneg_left cu (show 0 ≤ 5*(s:ℝ) by positivity)
    linarith only [h i,debt_nonneg a.count b.v,c,length,hs]
  have small : |expected s b i - target n s i| ≤ 1560*s := by
    cases i with
    | none =>
      have hg := g false true (by decide)
      rw [dur] at hg
      have v : |b.b false true - (n*Real.log 2 : ℝ)/2| ≤ 3106 := by
        change Gains.Within (10+1032*Gains.cubes (Dyadic.times ℝ (pairs n)))
          (b.b false true - 2*(1/2)*(1/2)*(n*Real.log 2)) at hg
        rw [abs_le]
        constructor <;> linarith only [hg.1,hg.2,cu]
      have w := mul_le_mul_of_nonneg_left v hs
      rw [← abs_of_nonneg hs,← abs_mul] at w
      rw [abs_of_nonneg hs] at w
      simp only [expected,target,↓reduceIte,abs_le]
      constructor <;> linarith [abs_le.mp w]
    | some j =>
      have hf := f j
      rw [dur] at hf
      have v : |b.g j - (n*Real.log 2 : ℝ)/2| ≤ 14 := by
        change Gains.Within (2+4*Gains.cubes (Dyadic.times ℝ (pairs n)))
          (b.g j - (1/2)*(n*Real.log 2)) at hf
        rw [abs_le]
        constructor <;> linarith only [hf.1,hf.2,cu]
      have w := mul_le_mul_of_nonneg_left v hs
      have unit : 0 ≤ b.v j ∧ b.v j ≤ 1 := by
        change Good b at good
        cases j <;> constructor <;> linarith only [good.1,good.2.1,good.2.2]
      simp only [expected,target,Option.some_ne_none,↓reduceIte,abs_le]
      have l := mul_le_mul_of_nonneg_left (abs_le.mp v).1 hs
      have u := mul_le_mul_of_nonneg_left (abs_le.mp v).2 hs
      constructor <;> linarith [mul_le_mul_of_nonneg_left unit.1 hs,
        mul_le_mul_of_nonneg_left unit.2 hs]
  refine (abs_sub_le _ (expected s b i) _).trans ((add_le_add sim small).trans ?_)
  linarith [show 0 ≤ (n:ℝ)*Population.r n by positivity]

end
end ThinMatmul.ActualGains

