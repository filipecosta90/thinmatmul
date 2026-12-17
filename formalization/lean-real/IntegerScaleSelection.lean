import IntegerScaleLayout

/-! Integer selection of the main scale and tilt from the three binary
lengths. The signed gap has positive numerator exactly when w(a+b)<ab. -/
set_option autoImplicit false
namespace ThinMatmul.IntegerScale
open Cascade ShortListScale
variable {a b w H j n m W : ℕ}

def gap (a b w : ℕ) := 2*(a*b - w*(a+b))
def denominator (a b : ℕ) := (a+b)^2
def upper (H j a b w : ℕ) :=
  ((H+j)*denominator a b + gap a b w - 1) / gap a b w

def enough (n W : ℕ) := 6*n*base n ≤ W.log2
instance (n W : ℕ) : Decidable (enough n W) := inferInstanceAs (Decidable (6*n*base n ≤ W.log2))

def select (H j a b w W : ℕ) :=
  Nat.findGreatest (fun n => enough n W) (upper H j a b w)

def tilt (H m a b w n : ℕ) :=
  if H*denominator a b ≤ gap a b w*n then 0 else m

noncomputable section

def size (a b : ℕ) := ((a:ℝ)+b)/2
def loss (a b w : ℕ) := (gap a b w:ℝ)/denominator a b

theorem enough_iff {x : ℝ} (hw : vol x = W) (wp : 0 < W) :
    enough n W ↔ 3*(n:ℝ)*Φ n ≤ x := by
  change 6*n*Φ n ≤ W.log2 ↔ _
  rw [log2_of_volume hw wp]
  push_cast
  constructor <;> intro h <;> linarith

theorem loss_pos (h : w*(a+b) < a*b) :
    0 < a+b ∧ 0 < loss a b w ∧ loss a b w ≤ κ (ratio a b) ∧
    (κ (ratio a b)-loss a b w)*size a b = w := by
  have p : 0 < a+b := Nat.lt_of_lt_of_le
    (Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt h)) (Nat.le_add_right a b)
  have t : (0:ℝ) < a+b := by exact_mod_cast p
  have g : 0 < gap a b w := by unfold gap; omega
  have e : κ (ratio a b) - loss a b w = 2*w/((a:ℝ)+b) := by
    unfold κ ratio loss gap denominator
    rw [Nat.cast_mul,Nat.cast_sub h.le]
    push_cast
    field_simp
    ring
  refine ⟨p,by unfold loss denominator; positivity,sub_nonneg.mp (by rw [e]; positivity),?_⟩
  rw [e,size]
  field_simp

theorem limit (h : w*(a+b) < a*b) (H j : ℕ) :
    upper H j a b w = ⌈((H:ℝ)+j)/loss a b w⌉₊ := by
  have g : 0 < gap a b w := by unfold gap; omega
  rw [upper,IntegerChoice.ceil_eq _ _ g,loss,div_div_eq_mul_div]
  push_cast
  rfl

theorem test (h : w*(a+b) < a*b) (H n : ℕ) :
    H*denominator a b ≤ gap a b w*n ↔ (H:ℝ) ≤ loss a b w*n := by
  have dp : 0 < denominator a b := Nat.pow_pos (loss_pos h).1
  rw [loss,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact_mod_cast Iff.rfl

theorem selected {x : ℝ} (hw : vol x = W) (wp : 0 < W) (H : ℕ) (h : w*(a+b) < a*b)
    (large : enough j W) :
    let ε := loss a b w
    let B := (H:ℝ)+j+1
    let n := select H j a b w W
    j ≤ n ∧ 3*(n:ℝ)*Φ n ≤ x ∧ (n:ℝ) ≤ B/ε ∧
      ((H:ℝ) ≤ ε*n ∨ ((n:ℝ)+1 ≤ B/ε ∧ x < 3*((n:ℝ)+1)*Φ (n+1))) := by
  intro ε B n
  have he : 0 < ε := (loss_pos h).2.1
  have hu : ε ≤ 1 := (loss_pos h).2.2.1.trans
    (by unfold κ; nlinarith [sq_nonneg (ratio a b - 1/2)])
  let M := upper H j a b w
  have eq : M = ⌈((H:ℝ)+j)/ε⌉₊ := limit h H j
  have enough' : ((H:ℝ)+j)/ε ≤ M := by rw [eq]; exact Nat.le_ceil _
  have high : (M:ℝ) ≤ B/ε := by
    rw [eq]
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ ((H:ℝ)+j)/ε)).le.trans
    rw [show B = (H:ℝ)+j+1 from rfl,add_div ((H:ℝ)+j) 1]
    exact add_le_add_right (show 1 ≤ 1/ε from (le_div_iff₀ he).mpr (by linarith)) _
  have base' : j ≤ M := by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact le_trans ((le_div_iff₀ he).mpr (by
      linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) j) hu,
        Nat.cast_nonneg (α:=ℝ) H])) enough'
  have cap : n ≤ M := Nat.findGreatest_le _
  have low : j ≤ n := Nat.le_findGreatest (P:=fun i => enough i W) base' large
  have ok : enough n W := Nat.findGreatest_spec (P:=fun i => enough i W) base' large
  refine ⟨low,(enough_iff hw wp).mp ok,(Nat.cast_le.mpr cap).trans high,?_⟩
  rcases eq_or_lt_of_le cap with e|lt
  · left
    rw [e,mul_comm]
    exact (le_add_of_nonneg_right (Nat.cast_nonneg j)).trans ((div_le_iff₀ he).mp enough')
  · right
    have bad : ¬enough (n+1) W := fun e => Nat.not_succ_le_self n
      (Nat.le_findGreatest (P:=fun i => enough i W) lt e)
    rw [enough_iff hw wp,Nat.cast_add,Nat.cast_one] at bad
    exact ⟨(by exact_mod_cast (show n+1 ≤ M from lt) : (n:ℝ)+1 ≤ M).trans high,
      not_le.mp bad⟩

end
end ThinMatmul.IntegerScale
