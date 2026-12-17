import GrowTop
import GrowPaySize
import GrowAdvance
import GrowForestInitial
import GrowScheduleSeed
import GrowTrace
import TossRootExact
import OcMultiBounds
import StraightPanel

/-! For Lemma 3.1, build the narrow panels and interpolate a single
root of length n. Every successful terminal box earns the same reward,
at the target width 2^(x/4-2d). -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 262144
noncomputable section
namespace ThinMatmul.Border.Grow
open Filter Real
open Rate (ell)
open Fine (pow size)
universe u
variable {δ : ℝ}

private theorem panel_price {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    (1+t)*(1+t)*(1+15*t) ≤ 1+63*t := by
  have sq := mul_le_mul_of_nonneg_left hu ht
  nlinarith only [sq,mul_le_mul_of_nonneg_left sq ht]

private theorem panel_side {d a c t : ℝ} (hp : 0 < d) (lo : δ*d ≤ a)
    (room : 2*c*262144 ≤ δ) (v : ℕ) (hv : v = ⌊pow (2*c*d)⌋₊)
    (ht : t = pow (-(c*d))) (cp : 0 < c) :
    v^262144 ≤ size a ∧ (size a:ℝ) ≤ (1+t)*pow a := by
  have large : 2*c*262144*d ≤ a := (mul_le_mul_of_nonneg_right room hp.le).trans lo
  constructor
  · apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg v)
      (show (v:ℝ) ≤ pow (2*c*d) by rw [hv];exact Nat.floor_le (Fine.pos _).le) _).trans ?_
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    refine (Fine.mono ?_).trans (Nat.le_ceil _)
    push_cast
    linarith only [large]
  · apply Fine.side_near
    rw [ht]
    exact Fine.mono (by linarith [mul_pos cp hp])

theorem narrow_seed {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/128) :
    ∀ᶠ x:ℝ in atTop, ∀ d : ℕ, (ell x:ℝ)^3 ≤ d →
    ∀ (K : Type u) [Field K], Strip.Small K δ d (2*(d:ℝ)) (1/x) (Flex.c δ) := by
  let c := Flex.c δ
  have cp : 0 < c := by unfold c Flex.c;positivity
  have room : 2*c*262144 ≤ δ := by
    have sm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hu 2) hd.le
    unfold c Flex.c
    linarith
  filter_upwards [seed_slack cp cp 10] with x start
  intro d h K inst a b la ua lb ub
  obtain ⟨yp,big,save⟩ := start d h
  let v := ⌊pow (2*c*d)⌋₊
  let t := pow (-(c*d))
  have tp : 0 < t := Fine.pos _
  have tu : t ≤ 1 := by
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have small : 1024*t ≤ 1/x := by
    rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ)<2),show (2:ℝ)^(10:ℝ)=1024 by norm_num] at save
    exact save
  obtain ⟨vp,wide⟩ := Strip.width_floor big (le_refl (2*c*d))
  have pv : (0:ℝ) < v := Nat.cast_pos.mpr vp
  have tv : 1 ≤ t*v := by
    have lower : pow (c*d) ≤ (v:ℝ) := (le_logb_iff_rpow_le (by norm_num) pv).mp wide
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lower tp.le)
    unfold t
    rw [← Fine.prod,neg_add_cancel]
    exact (Real.rpow_zero _).ge
  obtain ⟨sa,aa⟩ := panel_side yp la room v rfl rfl cp
  obtain ⟨sb,ab⟩ := panel_side yp lb room v rfl rfl cp
  obtain ⟨P,ok,count,_⟩ := Straight.panel sa sb vp
  refine ⟨v,P.products,vp,(exact_terms (Cascade.decompose K ok)).ranked,?_,wide,?_⟩
  · have count' : (P.products:ℝ)*v ≤ (size a:ℝ)*size b*((v:ℝ)+15) := by exact_mod_cast count
    have price : (P.products:ℝ) ≤ (size a:ℝ)*size b*(1+15*t) := by
      apply le_of_mul_le_mul_right _ pv
      refine count'.trans ?_
      rw [mul_assoc _ (1+15*t)]
      exact mul_le_mul_of_nonneg_left (by linarith only [tv]) (by positivity)
    refine price.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul aa ab (by positivity) (by have := Fine.pos a;positivity)) (by positivity)).trans ?_)
    have lim : (1+t)*(1+t)*(1+15*t) ≤ 1+1/x :=
      (panel_price tp.le tu).trans (by linarith only [small,tp])
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    unfold t Fine.pow at lim ⊢
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right lim
      (mul_nonneg (Fine.pos a).le (Fine.pos b).le))
  · obtain ⟨_,_,_,_,_,_,_,_,_,har⟩ := Strip.formula_coordinates hd yp la ua lb ub
    linarith only [big,wide,har]

end ThinMatmul.Border.Grow

/- The grid only needs a reserve proportional to the size of one group. -/
namespace ThinMatmul.Border.Grow
open Real Paired Fine
open Rate (ell)
variable {x c R : ℝ} {n q j I J : ℕ}

theorem Partition.store_small (h : Partition x c n q j) (hI : pow (c*n) ≤ I) :
    (grid (ell x):ℝ)*Grid.capacity (grid (ell x)) (height (ell x) j) ≤
      (I:ℝ)*survival (grid (ell x)) (Fine.cutoff (ell x))^q := by
  have val : pow (2*(c*n/2)) ≤ I := by rw [show 2*(c*n/2)=c*n by ring]; exact hI
  refine le_trans ?_ (cushion h.hi val le_rfl)
  have fg := grid_fine h.hi
  have cap : (Grid.capacity (grid (ell x)) (height (ell x) j):ℝ) ≤
      (2*(grid (ell x):ℝ)*height (ell x) j)^3 := by
    exact_mod_cast Global.raw_capacity (show 0 < grid (ell x) by omega) (height (ell x) j)
  refine (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _)).trans ?_
  rw [grid_eq,height_eq,←pone,←prod,←prod,ppower,←prod]
  apply mono
  have u := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (ell x)) h.qp
  have v : 0 ≤ (j:ℝ)*ell x := by positivity
  unfold coarse
  push_cast
  linarith only [h.room,u,v,big h.hi]

theorem Partition.seed_prepare {a : Tail.Jobs} (h : Partition x c n q j)
    (hI : pow (c*n) ≤ I)
    (step : a.map Prod.fst = Dyadic.times ℝ (Tail.Toss.wide n)) :
    ∃ g : Chunks, g.length ≤ q ∧
      Setup n (grid (ell x)) (height (ell x) j) (Fine.bound (ell x)) (band n) I q
        (Fine.cutoff (ell x)) (leak (ell x)) (fun _ => c*n) (fun _ => 20*x) a g := by
  obtain ⟨g,cost,s⟩ := h.prepare (Nat.le_ceil (pow ((n:ℝ)/2))) step
  exact ⟨g,cost,s.fine,s.divide,s.cap,s.tau,s.small,s.positive,s.groups,s.moves,
    h.store_small hI,s.room,s.rate,s.cover,s.limit⟩

theorem split_small {y : ℝ} (hc : 0≤c*n) (hx : 128≤x) (hy : c*n + ell x + 2 ≤ y-n)
    (hj : pow y ≤ J) :
    ∃ I:ℕ, 2^n*I ≤ J ∧ pow (c*n) ≤ I ∧
      (1-1/x)*(J:ℝ) ≤ (I:ℝ)*2^n ∧ pow (y-n-1) ≤ I := by
  let w := (J:ℝ)/2^n
  let I := ⌊w⌋₊
  have eq : w*2^n = J := div_mul_cancel₀ _ (by positivity)
  have low : pow (y-n) ≤ w := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2^n)
    rw [eq,←npow,←prod,sub_add_cancel]
    exact hj
  have use : x ≤ w := (scale_bound hx).trans ((mono
    (show (ell x:ℝ)≤y-n by linarith [(Nat.cast_nonneg (α:=ℝ) n)])).trans low)
  have pw : 0≤w := by linarith
  have upper : (I:ℝ)*2^n ≤ J :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le pw) (by positivity)).trans_eq eq
  have fresh : w < I+1 := Nat.lt_floor_add_one w
  have keep : pow (y-n-1) ≤ I := by
    have e : 2*pow (y-n-1)=pow (y-n) := by rw [←pone,←prod,add_sub_cancel]
    linarith
  have ratio : 1 ≤ (1/x)*w := by
    rw [one_div,inv_mul_eq_div,one_le_div (by linarith : 0<x)]
    exact use
  have floor : (1-1/x)*w ≤ I := by linarith only [fresh,ratio]
  refine ⟨I,?_,?_,?_,keep⟩
  · rw [Nat.mul_comm]
    exact_mod_cast upper
  · exact (mono (by linarith [(Nat.cast_nonneg (α:=ℝ) (ell x))])).trans keep
  have paid := mul_le_mul_of_nonneg_right floor (by positivity : (0:ℝ)≤2^n)
  rwa [mul_assoc,eq] at paid

theorem pay_small {y : ℝ} (hr : 1≤R) (hl : 16 ≤ ell x) (hx : 128 ≤ x) (hc : 0≤c*n)
    (hn : R*(ell x:ℝ)^3≤n) (nx : (n:ℝ)≤x)
    (hy : c*n + ell x + 2 ≤ y-n) (hj : pow y ≤ J) :
    ∃ I:ℕ, 2^n*I ≤ J ∧ pow (c*n) ≤ I ∧
      ∀ t:ℕ, (t:ℝ) ≤ R*ell x →
        (1-2*(1/x))*(J:ℝ) ≤ (I:ℝ)*2^n*((1-Grid.loss (grid (ell x)))^11)^t ∧
        (t:ℝ)*leak (ell x) ≤ 1/x ∧
        ∀ h:ℝ, pow (-(150*R*(ell x:ℝ)^2)) ≤ h →
          pow (y-n-151*R*(ell x:ℝ)^2) ≤ (I:ℝ)*h := by
  obtain ⟨I,top,room,ratio,rest⟩ := split_small hc hx hy hj
  refine ⟨I,top,room,?_⟩
  intro t ht
  obtain ⟨safe,risk⟩ := root_cost hl hx (time_bound hr hl hn nx ht)
  have fee : 0 ≤ 1-1/x := sub_nonneg.mpr ((div_le_one (by linarith : 0<x)).mpr (by linarith))
  refine ⟨?_,risk,?_⟩
  · refine le_trans ?_ (mul_le_mul ratio safe fee (by positivity))
    have m : 1-2*(1/x) ≤ (1-1/x)*(1-1/x) := by linarith [sq_nonneg (1/x)]
    linarith only [mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (α:=ℝ) J)]
  intro h hh
  refine le_trans ?_ (mul_le_mul rest hh (pos _).le (Nat.cast_nonneg _))
  rw [← prod]
  apply mono
  have a := mul_le_mul hr (one_le_pow₀ (show (1:ℝ)≤ell x by linarith [big hl]) (n:=2))
    zero_le_one (by linarith : 0≤R)
  linarith only [a]

end ThinMatmul.Border.Grow

/- Choose a panel of size d and one root of length n. -/
namespace ThinMatmul.Border.Grow.One
open Filter Real Paired
open Rate (ell)
open Tail.Toss.Root (factor slope occupation Pass)
open Fine (lg pow goal size right left)
universe u

abbrev δ : ℝ := 1/128
abbrev C : ℝ := factor δ

theorem dp : 0 < δ := by norm_num [δ]
theorem du : δ ≤ 1/4 := by norm_num [δ]
theorem cp : 1 ≤ C := by norm_num [C,factor,δ]

structure Data (R c x : ℝ) (n d : ℕ) : Prop where
  xp : 128 ≤ x
  hl : 16 ≤ ell x
  small : 32*(d:ℝ) ≤ x
  low : x-4*d-1 ≤ (n:ℝ)
  up : (n:ℝ) ≤ x-4*d
  side : c*n ≤ Flex.c δ*d
  scale : R*(ell x:ℝ)^3 ≤ n
  panel : (ell x:ℝ)^3 ≤ d
  price : 2048*R*(ell x:ℝ)^2 ≤ d
  dev : 16*C*√((n:ℝ)*ell x) ≤ d

variable {R c x : ℝ} {n d : ℕ} {K : Type u} [Field K] {V W : Box}

/- A successful path retains enough copies to fill the target. -/
theorem Data.big (p : Data R c x n d) (hr : 1 ≤ R) : 2048*(ell x:ℝ) ≤ d := by
  have hl := Fine.big p.hl
  have sq : (ell x:ℝ) ≤ (ell x:ℝ)^2 := by nlinarith
  linarith only [p.price,sq,le_mul_of_one_le_left (sq_nonneg (ell x:ℝ)) hr]

theorem Data.short (p : Data R c x n d) : (n:ℝ) ≤ x :=
  p.up.trans (by linarith [Nat.cast_nonneg (α:=ℝ) d])

theorem Data.ok (p : Data R c x n d) (hr : 1≤R) :
    c*n + ell x + 2 ≤ x - 2*d - n := by
  have le : c*n ≤ d := p.side.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (rates dp du).2)
  linarith only [p.up,le,p.big hr,Fine.big p.hl]

theorem Data.terminal (p : Data R c x n d) (hr : 1≤R)
    (init : Fine.Seed V (1/2) d (2*d) (Flex.c δ)) {m t : ℕ}
    (num : pow (x-2*d-n-151*R*(ell x:ℝ)^2) ≤ m)
    (ht : (t:ℝ) ≤ R*ell x)
    (dr : (t:ℝ)*(14*Grid.loss (Fine.grid (ell x))) ≤ 1/2)
    {a : Tail.Jobs} (ok : ∀ q ∈ a, 0 < q.1 ∧ 2*q.1 ≤ 1)
    (b : List Bool) (len : b.length = (Tail.moves a).length)
    (pass : Pass n (1/2) (slope δ) C (ell x) a b)
    (close : Close (Fine.grid (ell x)) t V W (scores a b)) :
    Earn K W m (size (x/2)) (size (x/4 - 2*d)) (1-2*(1/x)) := by
  have point (i : Tail.Mark) :
      |lg (W (Global.rewardLeg i))-lg (V (Global.rewardLeg i))-Tail.bits a b i| ≤
        12*R*(ell x:ℝ)^2 := by
    have e := point_error hr p.hl ht dr close (Global.rewardLeg i)
    unfold scores at e
    rw [bits_score a ok b len i none] at e
    exact e
  have e0 := abs_le.mp (point none)
  have e2 := abs_le.mp (point (some false))
  simp only [Global.rewardLeg] at e0 e2
  have E := p.dev
  have L := p.low
  have U := p.up
  have S := p.price
  have large := p.big hr
  have hl := Fine.big p.hl
  have L0 : 0≤(ell x:ℝ) := by positivity
  have ne := pass.near
  have nu := abs_nonneg (occupation a b - n/2)
  have nb := abs_nonneg (Tail.bits a b (some false) - 1/2*n)
  have low := (abs_le.mp (show |occupation a b - n/2| ≤ C*√((n:ℝ)*ell x)
    from le_trans (le_add_of_nonneg_left nb) ne)).1
  have side := abs_le.mp (show |Tail.bits a b (some false) - 1/2*n| ≤ C*√((n:ℝ)*ell x)
    from le_trans (le_add_of_nonneg_right nu) ne)
  have wide := (abs_le.mp pass.corrected).1
  unfold Tail.Toss.κ at wide
  have pay : C*(ell x:ℝ) ≤ C*√((n:ℝ)*ell x) := by
    have root : (ell x:ℝ) ≤ √((n:ℝ)*ell x) := by
      apply Real.le_sqrt_of_sq_le
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith only [p.small,L,large,hl,p.xp]) L0
    exact mul_le_mul_of_nonneg_left root (zero_le_one.trans cp)
  have xp : 0<x := by linarith [p.xp]
  have iv : 0 ≤ lg (V 0) := le_trans
    (mul_nonneg (rates dp du).1.le (Nat.cast_nonneg _)) (init.size 0).1
  have w : x/4 - 2*d ≤ lg (W 0) := by
    linarith only [e0.1,wide,low,iv,L,large,hl,S,E,pay]
  have small : lg (W 2)+ell x ≤ x/2 := by
    linarith only [e2.2,init.cap,U,S,E,side.2,large,hl]
  have lots : x/2+1 ≤ lg (W 2)+(x-2*d-n-151*R*(ell x:ℝ)^2-ell x) := by
    linarith only [e2.1,init.right,U,S,E,side.1,large,hl]
  refine finish (Fine.side_pos _) ((div_le_iff₀ xp).mpr (by linarith [p.xp]))
    (Fine.small_power (close 0).1 w)
    (Flex.small_side (close 2).1 p.xp (ell_log x) small) ?_
  have mass := Flex.opposite (close 2).1 lots (by positivity)
  rw [one_div,inv_mul_eq_div,div_mul_eq_mul_div,le_div_iff₀ xp]
  refine (mul_le_mul mass (ell_pow p.xp) xp.le
    (mul_nonneg (Nat.cast_nonneg _) (Fine.pos _).le)).trans ?_
  rw [mul_assoc,←Fine.prod,sub_add_cancel,mul_comm]
  exact mul_le_mul_of_nonneg_right num (Nat.cast_nonneg _)

/- The reward is constant on all successful paths. -/
theorem Data.earn (p:Data R c x n d) (hr:1≤R) (hc:0<c)
    {q j:ℕ} (budget : (q:ℝ) ≤ R*ell x) (part : Partition x c n q j)
    (init : Fine.Seed V (1/2) d (2*d) (Flex.c δ))
    {J : ℕ} (many : pow (x-2*d) ≤ J) :
    Earn K V J (size (x/2)) (size (x/4 - 2*d)) (1-6/x) := by
  have xp : 0<x := by linarith [p.xp]
  have xc : 1 ≤ x := by linarith [p.xp]
  have sz : Sizes V (fun _ => c*n) (fun _ => 20*x) := by
    intro i
    exact ⟨init.pos i,p.side.trans (init.size i).1, (init.size i).2.trans (by linarith [p.small])⟩
  let f : ℝ → ℝ := fun _ => 1
  have hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1 := fun _ => ⟨zero_le_one,le_rfl⟩
  obtain ⟨z,toss⟩ := Tail.Toss.Root.exact_reward dp (by linarith [p.xp] : 2≤x)
    p.short (show δ≤1/2 by norm_num [δ]) (by norm_num [δ]) (ell_log x) f hf
  rw [← Tail.Toss.Root.mesh_exact] at toss
  have times := Fine.schedule_eq n z
  obtain ⟨I,fit,large,payment⟩ := pay_small hr p.hl p.xp (show 0≤c*n by positivity)
    p.scale p.short (p.ok hr) many
  obtain ⟨g,time,spec⟩ := part.seed_prepare large times
  have gt := (Nat.cast_le.mpr time).trans budget
  obtain ⟨cost,err,save⟩ := payment g.length gt
  have neg : 1/x^5 ≤ 1/x := one_div_le_one_div_of_le xp
    (le_self_pow₀ xc (by decide : 5 ≠ (0:ℕ)))
  rw [show 1-6/x=1-(2*(1/x)+4*(1/x)) by ring]
  refine pay (v:=f) (σ:=1/2) (c:=slope δ) (C:=factor δ) (l:=ell x)
    spec time sz fit cost err (by positivity) (by rw [←mul_div_assoc,div_le_iff₀ xp];linarith [p.xp])
    hf ?_ le_rfl (by positivity) ?_
  · have eq : Occupancy.occupy (Tail.Toss.times n) false f = 1 := Occupancy.occupy_const _ _ _
    rw [eq] at toss
    exact le_trans (sub_le_sub_left neg _) toss
  intro W N number b len pass close
  exact p.terminal hr init ((save _ (Partition.retain p.hl budget time)).trans number)
    gt (part.losses time) spec.jobs_good b len pass close

end ThinMatmul.Border.Grow.One
end
