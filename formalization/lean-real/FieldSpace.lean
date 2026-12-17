import FieldTape
/-! The word size and the amplification power are chosen before
the dimensions. Bound the address space even for discarded fields
and a freshly generated tape on each query. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Field
open Real Filter WordRAM Straight
open PackedRam (width blocks lanes blocks_min)
variable {d e f a b c t k h C n p r L w D : ℕ}
variable {x R U V Y z i j l M u : ℝ}
variable {P : ParserCharge} {T : Mesh.Tariff}

noncomputable def words (Y U : ℝ) (C k : ℕ) :=
  wordScale (windowRatio Y) U Y C (factor C k)

theorem address (hY : 0<Y) (hU : 0 ≤ U) (hn : 1 < (n:ℝ))
    (win : Window n Y 1 ⌈(n:ℝ)^U⌉₊ ⌈(n:ℝ)^Y⌉₊ h)
    (hz : z ≤ (n:ℝ)^U) (k C : ℕ) :
    let w := words Y U C k
    capacity h C ≤ 2^(w*h) ∧ logb 2 n ≤ windowRatio Y * ((w*h:ℕ):ℝ) ∧
    ((w*h:ℕ):ℝ) ≤ w*logb 2 n ∧
    ((factor C k:ℝ)+1024)*z < ((2^(w*h):ℕ):ℝ) := by
  let d := ⌈(n:ℝ)^U⌉₊
  let f := ⌈(n:ℝ)^Y⌉₊
  have bound := address_bound win hU hY.le le_rfl le_rfl
    (le_refl (factor C k*(d*f))) C
  have hf : 0 < f := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨bound.room,bound.lower,bound.upper,?_⟩
  have high : z ≤ ((d*f:ℕ):ℝ) :=
    hz.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hf)))
  refine (mul_le_mul_of_nonneg_left high (by positivity)).trans_lt ?_
  rw [add_mul]
  exact_mod_cast bound.addresses

def Presented {p : ℕ} (P : ParserCharge) (T : Mesh.Tariff)
    (C h w n : ℕ) (i j l u : ℝ) :=
  let x := logb 2 n
  let k := power P T
  let t := k+3
  let a := side (i*(x/t))
  let b := side (j*(x/t))
  let c := side (l*(x/t))
  Executed C h (side (i*x)) (side (j*x)) (side (l*x)) k (Mesh.build a b c).P
    (Mesh.charge P T a b c) (2^(w*h)) ((2:ℝ)^(u*x)) (p:=p)

theorem realize (hp : 2 ≤ p) (hr : 0 < r)
    (bill : Paid P T i j l (logb 2 n) u)
    (hh : 0 < h) (budget : 2^(16*h) ≤ side (i*logb 2 n)*side (l*logb 2 n))
    (fit : r*PackedRam.width p ≤ C*h)
    (room : capacity h C ≤ 2^(w*h))
    (limit : ((factor C (power P T):ℝ)+1024)*(2:ℝ)^(u*logb 2 n) < ((2^(w*h):ℕ):ℝ)) :
    Presented P T C h w n i j l u hp r := by
  have ht : 0 < power P T+3 := by omega
  have hb := (Monic.digits_bits hp r).le.trans fit
  have pos : 0 < lengthBits 0 (Monic.digits hp r) := by
    rw [Monic.digits_bits];apply Nat.mul_pos hr; unfold PackedRam.width;omega
  have run := bill.2.2 hh budget pos hb (Monic.digits_valid hp r)
  obtain ⟨df,qw⟩ := volume (side_pos _) (side_pos _) (side_pos _) ht bill.1
    (scale_le ht i _) (scale_le ht l _) bill.2.1
  exact execute hp (side_pos _) (side_pos _) (side_pos _) bill.1 hh budget fit
    df qw run room limit

end ThinMatmul.Aspect.Mesh.Field
