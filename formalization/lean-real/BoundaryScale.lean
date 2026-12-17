import BoundarySharp
import GroupedWidth
import ShortListScale

/-! # The integer scales in the sharp boundary estimate

The first size is the largest admissible integer. The second one is
the floor of x divided by the full transfer denominator. These choices
are independent of the tolerance in the leading coefficient.
-/
namespace ThinMatmul.SharpBoundary
open Real Filter Topology
open Population (ell r mesh_size)
open BlockVariance (sigma)
open ShortListScale (scale Φ scale_one)
noncomputable section

def quotient (K D : ℝ) (n : ℕ) (x : ℝ) := ⌊x / ((n:ℝ)+K*scale n+D)⌋₊

def xi (x : ℝ) : ℝ := (logb 2 x/x)^(2/7:ℝ)

variable {n : ℕ} {K D A κ x Δ C ε : ℝ}

private theorem ell_bound (hn : 2 ≤ n) (hx : 2 ≤ x) (size : ((n-1:ℕ):ℝ) ≤ x) :
    (ell n : ℝ) ≤ 2*logb 2 x := by
  have xp : 0 < x := by linarith
  have one : 1 ≤ logb 2 x :=
    (le_logb_iff_rpow_le (by norm_num) xp).mpr (by simpa using hx)
  have small : ((n-1).log2:ℝ) ≤ logb 2 x := by
    apply (le_logb_iff_rpow_le (by norm_num) xp).mpr
    rw [Real.rpow_natCast]
    apply le_trans _ size
    exact_mod_cast Nat.log2_self_le (by omega : n-1 ≠ 0)
  unfold ell
  push_cast
  linarith

theorem scale_bound (hn : 513 ≤ n) :
    scale n/(n:ℝ) ≤ 8*GroupedWidth.overhead n := by
  have lo : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have np : (0:ℝ) < n := by linarith
  have h := ell_bound (n := n) (by omega) lo (by exact_mod_cast Nat.sub_le n 1)
  have g : (r n:ℝ) ≤ 2*√(n:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt np.le]
    have bound : (r n:ℝ)^2 ≤ 4*n := by rw [sq]; exact_mod_cast (mesh_size (by omega : 257 ≤ n)).2.2
    linarith
  have e := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
  have j := mul_le_mul g e (sq_nonneg _) (by positivity)
  unfold GroupedWidth.overhead scale sigma
  push_cast
  have root := Real.sqrt_pos_of_pos np
  apply (div_le_iff₀ np).mpr
  calc
    _ = (r n:ℝ)*(ell n:ℝ)^2 := by ring
    _ ≤ (2*√(n:ℝ))*(2*logb 2 n)^2 := j
    _ = _ := by field_simp; rw [Real.sq_sqrt np.le]; ring

private theorem mass (hn : 513 ≤ n) (hx : 3*(n:ℝ)^2*Φ n ≤ x) :
    (n:ℝ)^2 ≤ x ∧ (n:ℝ) ≤ x ∧ 0 < x := by
  have np : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : 1 ≤ (Φ n:ℝ) := by
    have := (BlockVariance.parameters hn).1
    exact_mod_cast (Nat.mul_pos (by omega : 0 < n) (by omega : 0 < sigma n))
  have e := le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 3*n^2) hp
  constructor
  · nlinarith
  · constructor <;> nlinarith

private theorem floor_error {m z : ℝ} (hp : 0 < m) (hz : 0 ≤ z) (hx : m^2 ≤ x) :
    let q := (⌊x/(m+z)⌋₊ : ℝ)
    m*q ≤ x ∧ 1-(z+1)/m ≤ m*q/x := by
  have xp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have denom : 0 < m+z := by positivity
  let q := (⌊x/(m+z)⌋₊ : ℝ)
  have top : q*(m+z) ≤ x := (le_div_iff₀ denom).mp (Nat.floor_le (by positivity))
  have lo : x/(m+z)-1 ≤ q := by
    have h : x/(m+z) < q+1 := Nat.lt_floor_add_one _
    linarith
  have q0 : 0 ≤ q := Nat.cast_nonneg _
  refine ⟨by change m*q ≤ x; nlinarith,?_⟩
  calc
    _ = (1-z/m)-1/m := by ring
    _ ≤ m/(m+z)-m/x := by
      apply sub_le_sub
      · field_simp
        nlinarith
      · exact (div_le_div_iff₀ xp hp).mpr (by nlinarith)
    _ = m*(x/(m+z)-1)/x := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lo hp.le) xp.le

theorem quotient_bounds (hk : 0 ≤ K) (hd : 0 ≤ D) (hn : 513 ≤ n)
    (hx : 3*(n:ℝ)^2*Φ n ≤ x) :
    (n:ℝ)*quotient K D n x ≤ x ∧
    1-(K+D+1)*8*GroupedWidth.overhead n ≤ n*(quotient K D n x:ℝ)/x := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have one := scale_one hn
  have sp : 0 ≤ scale n := by linarith
  have e := floor_error np (by positivity : 0 ≤ K*scale n + D) (mass hn hx).1
  unfold quotient
  rw [add_assoc (n:ℝ)]
  refine ⟨e.1,le_trans (sub_le_sub_left ?_ _) e.2⟩
  calc
    _ ≤ (K+D+1)*scale n/n := div_le_div_of_nonneg_right (by nlinarith) np.le
    _ = (K+D+1)*(scale n/n) := by ring
    _ ≤ _ := by
      rw [mul_assoc (K+D+1) 8]
      exact mul_le_mul_of_nonneg_left (scale_bound hn) (by positivity)

variable {ns : ℕ → ℕ} {xs ds : ℕ → ℝ}

theorem quotient_ratio (hk : 0 ≤ K) (hd : 0 ≤ D) (hn : Tendsto ns atTop atTop)
    (large : ∀ᶠ i in atTop, 3*(ns i:ℝ)^2*Φ (ns i) ≤ xs i) :
    Tendsto (fun i => ns i*(quotient K D (ns i) (xs i):ℝ)/xs i) atTop (𝓝 1) := by
  have h := (GroupedWidth.overhead_zero.comp hn).const_mul ((K+D+1)*8)
  have low := h.const_sub 1
  rw [mul_zero,sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  · filter_upwards [hn.eventually (eventually_ge_atTop 513),large] with i nb l
    exact (quotient_bounds hk hd nb l).2
  · filter_upwards [hn.eventually (eventually_ge_atTop 513),large] with i nb l
    exact (div_le_one (mass nb l).2.2).mpr (quotient_bounds hk hd nb l).1


/-- Each possible failure at n+1 gives a bound on 1/n. Squaring the
first test keeps the dyadic parameter integral and introduces n^7. -/
theorem next_mass (hn : 513 ≤ n) (hx : 3*(n:ℝ)^2*Φ n ≤ x)
    (next : x < 3*((n+1:ℕ):ℝ)^2*Φ (n+1)) :
    x^2 ≤ 18432*(n:ℝ)^7*(logb 2 x)^2 := by
  have p : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  obtain ⟨_,le,pos⟩ := mass hn hx
  have u : ((n+1:ℕ):ℝ) ≤ 2*n := by push_cast; linarith
  have log := ell_bound (n := n+1) (by omega) (p.trans le) (by simpa using le)
  have root : (r (n+1):ℝ)^2 ≤ 8*n := by
    have e : (r (n+1):ℝ)^2 ≤ 4*((n+1:ℕ):ℝ) := by
      rw [sq]
      exact_mod_cast (mesh_size (by omega : 257 ≤ n+1)).2.2
    linarith
  have h : x ≤ 3*(2*n)^3*(r (n+1):ℝ)*(2*logb 2 x) := by
    apply le_trans next.le
    rw [Φ,sigma,Nat.cast_mul,Nat.cast_mul]
    have e := pow_le_pow_left₀ (Nat.cast_nonneg _) u 3
    calc
      _ = 3*((n+1:ℕ):ℝ)^3*(r (n+1):ℝ)*ell (n+1) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left e (by norm_num)) (by positivity)) log
        (by positivity) (by positivity)
  calc
    _ ≤ (3*(2*n)^3*(r (n+1):ℝ)*(2*logb 2 x))^2 := pow_le_pow_left₀ pos.le h 2
    _ = (3*(2*(n:ℝ))^3*(2*logb 2 x))^2*(r (n+1):ℝ)^2 := by ring
    _ ≤ (3*(2*(n:ℝ))^3*(2*logb 2 x))^2*(8*n) :=
      mul_le_mul_of_nonneg_left root (sq_nonneg _)
    _ = _ := by ring

theorem xi_bound (hn : 513 ≤ n) (hx : 3*(n:ℝ)^2*Φ n ≤ x)
    (next : x < 3*((n+1:ℕ):ℝ)^2*Φ (n+1)) : 1/(n:ℝ) ≤ 5*xi x := by
  have p : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  obtain ⟨_,le,pos⟩ := mass hn hx
  have np : (0:ℝ) < n := by linarith
  have lg := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (by linarith : 1 ≤ x)
  have hr : xi x ^ 7 = (logb 2 x/x)^2 := by
    unfold xi
    rw [← Real.rpow_mul_natCast (by positivity),show (2/7:ℝ)*(↑(7:ℕ):ℝ) = 2 by norm_num,
      Real.rpow_two]
  have bound := next_mass hn hx next
  apply le_of_pow_le_pow_left₀ (by decide : 7 ≠ 0) (by unfold xi; positivity)
  rw [mul_pow,hr,div_pow,div_pow,one_pow,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  calc
    _ ≤ 18432*(n:ℝ)^7*(logb 2 x)^2 := bound
    _ = 18432*(logb 2 x)^2*(n:ℝ)^7 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) (by positivity)

def Fits (κ Δ x : ℝ) (n : ℕ) : Prop :=
  2 ≤ n ∧ 3*(n:ℝ)^2*Φ n ≤ x ∧ Δ*√(n:ℝ) ≤ κ

theorem maximal_bound (hk : 0 < κ) (hn : 513 ≤ n) (hx : 3*(n:ℝ)^2*Φ n ≤ x)
    (next : ¬ Fits κ Δ x (n+1)) :
    1/(n:ℝ) ≤ (5+2/κ^2)*(xi x+Δ^2) := by
  have p : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  obtain ⟨_,le,pos⟩ := mass hn hx
  have np : (0:ℝ) < n := by linarith
  have lg := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (by linarith : 1 ≤ x)
  have xp : 0 ≤ xi x := by unfold xi; positivity
  by_cases hit : 3*((n+1:ℕ):ℝ)^2*Φ (n+1) ≤ x
  · have e : κ < Δ*√((n+1:ℕ):ℝ) := lt_of_not_ge fun h => next ⟨by omega,hit,h⟩
    have sq := pow_le_pow_left₀ hk.le e.le 2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at sq
    push_cast at sq
    have z : 1/(n:ℝ) ≤ 2/κ^2*Δ^2 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff₀ np (by positivity)).mpr
      nlinarith [mul_nonneg (sq_nonneg Δ) (show 0 ≤ (n:ℝ)-1 by linarith)]
    exact z.trans (mul_le_mul (by linarith) (by linarith) (sq_nonneg _) (by positivity))
  · exact (xi_bound hn hx (lt_of_not_ge hit)).trans
      (mul_le_mul (le_add_of_nonneg_right (by positivity))
        (by nlinarith) xp (by positivity))

open scoped Classical in
def selected (κ Δ x : ℝ) := Nat.findGreatest (Fits κ Δ x) ⌊x⌋₊

/-- Each fixed integer is eventually available, even if the sequences
of widths and input sizes are not monotone. -/
theorem selected_available (hk : 0 < κ) (hx : Tendsto xs atTop atTop)
    (hd : Tendsto ds atTop (𝓝 0)) {m : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ i in atTop, m ≤ selected κ (ds i) (xs i) ∧
      Fits κ (ds i) (xs i) (selected κ (ds i) (xs i)) := by
  classical
  have low : Tendsto (fun i => ds i*√(m:ℝ)) atTop (𝓝 0) := by
    simpa using hd.mul_const (√(m:ℝ))
  filter_upwards [hx.eventually (eventually_ge_atTop (m:ℝ)),
    hx.eventually (eventually_ge_atTop (3*(m:ℝ)^2*Φ m)),low.eventually (gt_mem_nhds hk)]
    with i enough large small
  have ok : Fits κ (ds i) (xs i) m := ⟨hm,large,small.le⟩
  exact ⟨Nat.le_findGreatest (Nat.le_floor enough) ok,
    Nat.findGreatest_spec (Nat.le_floor enough) ok⟩

theorem selected_tendsto (hk : 0 < κ) (hx : Tendsto xs atTop atTop)
    (hd : Tendsto ds atTop (𝓝 0)) :
    Tendsto (fun i => selected κ (ds i) (xs i)) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  exact (selected_available hk hx hd (le_max_left 2 m)).mono fun i h =>
    (le_max_right _ _).trans h.1

theorem selected_max (hn : 513 ≤ selected κ Δ x) :
    ¬ Fits κ Δ x (selected κ Δ x + 1) := by
  classical
  intro h
  have le := (mass (by omega : 513 ≤ selected κ Δ x+1) h.2.1).2.1
  have clash : selected κ Δ x + 1 ≤ selected κ Δ x := Nat.le_findGreatest (Nat.le_floor le) h
  omega

def levelAt (κ : ℝ) (ds xs : ℕ → ℝ) (i : ℕ) := selected κ (ds i) (xs i)
def countAt (K D κ : ℝ) (ds xs : ℕ → ℝ) (i : ℕ) :=
  quotient K D (levelAt κ ds xs i) (xs i)

theorem selected_ratio (hk : 0 < κ) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hx : Tendsto xs atTop atTop) (hd : Tendsto ds atTop (𝓝 0)) :
    Tendsto (fun i => (levelAt κ ds xs i:ℝ)*countAt K D κ ds xs i/xs i) atTop (𝓝 1) :=
  quotient_ratio hK hD (selected_tendsto hk hx hd)
    ((selected_available hk hx hd (by decide : 2 ≤ 2)).mono fun _ h => h.2.2.1)

theorem selected_count (hk : 0 < κ) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hx : Tendsto xs atTop atTop) (hd : Tendsto ds atTop (𝓝 0)) :
    ∀ᶠ i in atTop, Φ (levelAt κ ds xs i) ≤ countAt K D κ ds xs i ∧
      0 < countAt K D κ ds xs i := by
  have ratio := selected_ratio hk hK hD hx hd
  filter_upwards [selected_available hk hx hd (by decide : 2 ≤ 513),
    ratio.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with i pick large
  let n := levelAt κ ds xs i
  let q := countAt K D κ ds xs i
  have hn : 513 ≤ n := pick.1
  have lower : 3*(n:ℝ)^2*Φ n ≤ xs i := pick.2.2.1
  have xp := (mass hn lower).2.2
  have high : (1:ℝ)/2*xs i < n*(q:ℝ) := (lt_div_iff₀ xp).mp large
  have np : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have e : (Φ n:ℝ) < q := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg n)
    have a := mul_le_mul_of_nonneg_right
      (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith) (Nat.cast_nonneg (Φ n))
    linarith [show 0 ≤ (n:ℝ)*(Φ n:ℝ) by positivity]
  have f : Φ n < q := by exact_mod_cast e
  exact ⟨f.le,Nat.lt_of_le_of_lt (Nat.zero_le _) f⟩

/-- The sharp gain estimate with all scale hypotheses discharged.
The log sizes x tend to infinity and the positive gaps Δ tend
to zero with ξ=o(Δ). No approximation of the integer q is assumed. -/
theorem sharp_scales (hK : 0 ≤ K) (hD : 0 ≤ D) (hA : 0 ≤ A) (hk : 0 < κ) (hc : 0 ≤ C)
    (he : 0 < ε) (hx : Tendsto xs atTop atTop) (pos : ∀ᶠ i in atTop, 0 < ds i)
    (hd : Tendsto ds atTop (𝓝 0)) (hξ : Tendsto (fun i => xi (xs i)/ds i) atTop (𝓝 0)) :
    ∀ᶠ i in atTop,
      let n := levelAt κ ds xs i
      let q := countAt K D κ ds xs i
      ∃ M : ℕ, 1 ≤ M ∧ (M:ℝ)^2 ≤ n ∧
        (κ+ds i)*xs i+xs i/n ≤ κ*xs i+2*κ*M*q-A*xs i/n ∧
        (2*(M:ℝ)^2*q/n+C*((Φ n:ℝ)+M*q/(n:ℝ)))/xs i ≤
          (1/(2*κ^2)+ε)*(ds i)^2 := by
  let n := levelAt κ ds xs
  have large : Tendsto (fun i => (n i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (selected_tendsto hk hx hd)
  have picked : ∀ᶠ i in atTop, 513 ≤ n i ∧ Fits κ (ds i) (xs i) (n i) :=
    selected_available hk hx hd (by decide : 2 ≤ 513)
  apply sharp (A := A) (Φ := fun i => (Φ (n i) : ℝ)) (5+2/κ^2) hk hc he large _ hd hξ _
    (selected_ratio hk hK hD hx hd)
  · filter_upwards [picked] with i h
    exact ⟨h.2.2.1,(quotient_bounds hK hD h.1 h.2.2.1).1,h.2.2.2⟩
  · filter_upwards [picked,selected_count hk hK hD hx hd,pos] with i h q d
    have np : (0:ℝ) < n i := by exact_mod_cast (show 0 < n i from lt_of_lt_of_le (by decide) h.1)
    exact ⟨⟨hA,hk,d.le,np,(mass h.1 h.2.2.1).2.2,by exact_mod_cast q.2⟩,d⟩
  · filter_upwards [picked] with i h
    exact maximal_bound hk h.1 h.2.2.1 (selected_max h.1)

end
end ThinMatmul.SharpBoundary
