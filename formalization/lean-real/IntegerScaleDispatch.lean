import IntegerScaleBudget
import IntegerScaleSigned

/-! Below the threshold, choose the main integer scale and tilt from the
three matrix dimensions. A missing request means that the dimension
test selected the ordinary product. The constants are fixed before the
dimensions are supplied. -/
set_option autoImplicit false
namespace ThinMatmul.IntegerScale
open Real Cascade ShortListScale BudgetTransfer

structure Parameters where
  L : ℕ
  D : ℕ
  H : ℕ
  j : ℕ
  m : ℕ

structure Request where
  n : ℕ
  M : ℕ
  q : ℕ
  deriving Repr

def request (p : Parameters) (W a b w : ℕ) : Option Request :=
  if enough p.j W ∧ distant a b w then
    let n := select p.H p.j a b w W
    some ⟨n,tilt p.H p.m a b w n,depth p.L p.D n W⟩
  else none

def choose (p : Parameters) (d f k : ℕ) : Option Request :=
  let W := d*f
  request p W (digits W d) (digits W f) (digits W k+1)

noncomputable section
variable {a b W d f k w : ℕ} {A C K σ : ℝ} {p : Parameters}

def Uses (p : Parameters) (a b W : ℕ) (A C K : ℝ) : Option Request → Prop
  | none => True
  | some u => u.q = depth p.L p.D u.n W ∧ u.M^2 ≤ u.n ∧
      Nonempty (Plan a b W p.L p.D u.n u.M A C K (radius W))

structure Settings (p : Parameters) (σ A C K : ℝ) : Prop where
  start : Uniform (σ/2) A C K p.L p.D p.H p.j
  large : 513 ≤ p.j
  compact : 2/σ ≤ p.j
  tilt : p.m^2 ≤ p.j
  pay : (p.H:ℝ) ≤ 4*(σ/2)^2*p.m

theorem settings (hs : 0 < σ) (hh : σ ≤ 1/2) :
    ∃ p : Parameters, ∃ A C K : ℝ, Settings p σ A C K := by
  obtain ⟨A,C,K,D,H,N,h⟩ := uniform (show 0 < σ/2 by positivity) (by linarith)
    (le_rfl : 184921 ≤ 184921)
  let m := ⌈(H:ℝ)/(4*(σ/2)^2)⌉₊
  let j := max (max N 513) (max (m^2) ⌈2/σ⌉₊)
  have jn : N ≤ j := by unfold j; omega
  refine ⟨⟨184921,D,H,j,m⟩,A,C,K,⟨h.bounds,h.fee,fun _ z => h.levels _ (jn.trans z)⟩,?_,?_,?_,?_⟩
  · change 513 ≤ j; unfold j; omega
  · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right ..).trans (le_max_right ..)))
  · exact (le_max_left ..).trans (le_max_right ..)
  · rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < 4*(σ/2)^2)).mp (Nat.le_ceil _)

theorem margin (hs : 0 < σ) (ok : Settings p σ A C K)
    (g : Accuracy W d f a b) (wp : 0 < W)
    (lo : σ ≤ aspect W f) (hi : aspect W f ≤ 1-σ)
    (big : enough p.j W) : σ/2 ≤ ratio a b ∧ ratio a b ≤ 1-σ/2 := by
  have e := (enough_iff (area wp) wp).mp big
  have v := (phi_bounds ok.large).1
  have x : (p.j:ℝ) ≤ radius W := by
    have q : (p.j:ℝ) ≤ p.j*(Φ p.j:ℝ) :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast v)
    linarith only [q,e,Nat.cast_nonneg (α:=ℝ) p.j]
  have w : (1:ℝ) ≤ W := by exact_mod_cast wp
  have h : 2/σ ≤ (a:ℝ)+b := by
    apply ok.compact.trans (x.trans ?_)
    unfold radius
    linarith only [g.low,g.large,le_mul_of_one_le_left (zero_le_one.trans g.large) w]
  have pos : 0 < (a:ℝ)+b := by exact_mod_cast g.den
  have q : 1/((a:ℝ)+b) ≤ σ/2 := by
    rw [div_le_iff₀ pos]
    linarith only [(div_le_iff₀ hs).mp h]
  constructor <;> linarith only [lo,hi,abs_le.mp (g.near.trans q)]

def price (p : Parameters) := 24*fee p.H p.j p.m
def saving (p : Parameters) := 8*savingDen ((p.H:ℝ)+p.j+1)

theorem costs (p : Parameters) : 1 ≤ price p ∧ 1 ≤ saving p ∧
    24*(3+2*(3*(p.j:ℝ)*Φ p.j)) ≤ price p := by
  have h : 1 ≤ (p.H:ℝ)+p.j+1 := by
    linarith [Nat.cast_nonneg (α:=ℝ) p.j,Nat.cast_nonneg (α:=ℝ) p.H]
  have x : 3+2*(3*(p.j:ℝ)*Φ p.j) ≤ fee p.H p.j p.m := le_max_left ..
  unfold price saving savingDen
  have y : 0 ≤ (p.j:ℝ)*Φ p.j := by positivity
  exact ⟨by linarith,by linarith [one_le_pow₀ (n:=3) h],by linarith⟩

theorem dispatch (hs : 0 < σ) (ok : Settings p σ A C K)
    (g : Accuracy W d f a b) (wp : 0 < W) (hw : W = d*f) (hk : 0 < k)
    (ew : w = digits W k+1) (lo : σ ≤ aspect W f) (hi : aspect W f ≤ 1-σ)
    (h : 0 < trueGap W f k) :
    Uses p a b W A C K (request p W a b w) ∧ Program W d f k (price p) (saving p) := by
  obtain ⟨hp,hk',cap⟩ := costs p
  have gx := (unit_gap g hk h).1
  have pen := penalty_one h gx
  have pos : 0 ≤ radius W := div_nonneg (bits_nonneg wp) (by norm_num)
  have y : 0 ≤ 3*(p.j:ℝ)*Φ p.j := by positivity
  unfold request
  split
  · rename_i good
    obtain ⟨large,far'⟩ := good
    have side := margin hs ok g wp lo hi large
    have room := (far g hk h ew far').1
    obtain ⟨plan,built⟩ := chosen_cost (area wp) wp pos ok.start (by positivity)
      side.1 side.2 room ok.large le_rfl large ok.tilt ok.pay
    have den : 1 ≤ savingDen ((p.H:ℝ)+p.j+1) := by
      have v : 1 ≤ (p.H:ℝ)+p.j+1 := by
        linarith [Nat.cast_nonneg (α:=ℝ) p.j,Nat.cast_nonneg (α:=ℝ) p.H]
      unfold savingDen
      linarith [one_le_pow₀ (n:=3) v]
    have bill : 1 ≤ fee p.H p.j p.m := by unfold price at cap; linarith
    refine ⟨⟨rfl,?_,plan⟩,program g hk h ew far' wp den bill built⟩
    change tilt p.H p.m a b w (select p.H p.j a b w W)^2 ≤ select p.H p.j a b w W
    unfold IntegerScale.tilt
    split
    · simp
    exact ok.tilt.trans (selected (area wp) wp p.H room large).1
  · rename_i bad
    refine ⟨trivial,direct g hk h hw hk' ?_⟩
    by_cases large : enough p.j W
    · have short := close g wp hk h ew (fun v => bad ⟨large,v⟩)
      have up : radius W ≤ 4*(2/trueGap W f k) := by
        rw [←mul_div_assoc,le_div_iff₀ h]
        linarith only [short]
      have q := (WordRAM.Gap.factor h gx).1
      linarith only [up,q,pen,mul_le_mul_of_nonneg_right
        (show 9 ≤ price p by linarith only [y,cap]) (zero_le_one.trans pen)]
    · have small := not_le.mp (mt (enough_iff (area wp) wp).mpr large)
      exact le_trans (by linarith only [small,cap,y] : 1+2*radius W ≤ price p)
        (le_mul_of_one_le_right (zero_le_one.trans hp) pen)

end
end ThinMatmul.IntegerScale
