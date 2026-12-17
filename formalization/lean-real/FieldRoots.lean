import FieldSpace
import UniformShapeRoots

/-! The executable input to the small compiler consists of the three
rounded integer roots. The same address allowance covers testing the
candidate roots and the generated field evaluator. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Field
open Real Filter WordRAM Straight
open PackedRam (width blocks lanes blocks_min)
variable {d e f a b c t k h C n p r L w D : ℕ}
variable {x R U V Y z i j l M u : ℝ}
variable {P : ParserCharge} {T : Mesh.Tariff}

def full (C k : ℕ) := factor C k + Transition.rootRate (k+3)
def reserve (C k : ℕ) := full C k + 2^(k+3)
noncomputable def wordLimit (Y U : ℝ) (C k : ℕ) :=
  wordScale (windowRatio Y) U Y C (reserve C k)

theorem available (hY : 0<Y) (hU : 0 ≤ U) (hn : 1 < (n:ℝ))
    (win : Window n Y 1 ⌈(n:ℝ)^U⌉₊ ⌈(n:ℝ)^Y⌉₊ h)
    (hz : z ≤ (n:ℝ)^U) (k C : ℕ) :
    let w := wordLimit Y U C k
    capacity h C ≤ 2^(w*h) ∧ logb 2 n ≤ windowRatio Y * ((w*h:ℕ):ℝ) ∧
    ((w*h:ℕ):ℝ) ≤ w*logb 2 n ∧
    ((reserve C k:ℝ)+1024)*z < ((2^(w*h):ℕ):ℝ) := by
  let d := ⌈(n:ℝ)^U⌉₊
  let f := ⌈(n:ℝ)^Y⌉₊
  have bound := address_bound win hU hY.le le_rfl le_rfl
    (le_refl (reserve C k*(d*f))) C
  have hf : 0 < f := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨bound.room,bound.lower,bound.upper,?_⟩
  have high : z ≤ ((d*f:ℕ):ℝ) :=
    hz.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hf)))
  refine (mul_le_mul_of_nonneg_left high (by positivity)).trans_lt ?_
  rw [add_mul]
  exact_mod_cast bound.addresses


structure Sized (P : ParserCharge) (T : Mesh.Tariff) (C h w d e f p r : ℕ) (z : ℝ) : Prop where
  left : 0<d
  middle : 0<e
  right : 0<f
  width : 0<r
  hh : 0<h
  room : capacity h C ≤ 2^(w*h)
  budget : 2^(16*h) ≤ d*f
  len : r*PackedRam.width p ≤ C*h
  df : ((d*f:ℕ):ℝ) ≤ z
  cost : let t := power P T+3
         let b := Mesh.build (root d t) (root e t) (root f t)
         (b.P.work:ℝ)^t ≤ z

def Run (P : ParserCharge) (T : Mesh.Tariff) (C h w d e f : ℕ) (hp : 2 ≤ p) (r : ℕ) (z : ℝ) :=
  let k := power P T
  let t := k+3
  let a := WordRAM.root d t
  let b := WordRAM.root e t
  let c := WordRAM.root f t
  let W : ℕ := 2^(w*h)
  Transition.Roots t d e f z ∧ ((reserve C k:ℝ)+1024)*z < (W:ℝ) ∧
    Executed C h d e f k (Mesh.build a b c).P (Mesh.charge P T a b c) W z hp r ∧
    Sized P T C h w d e f p r z

theorem rooted (hp : 2 ≤ p) (hr : 0 < r)
    (bill : Paid P T i j l (logb 2 n) u)
    (hh : 0 < h) (budget : 2^(16*h) ≤ side (i*logb 2 n)*side (l*logb 2 n))
    (fit : r*PackedRam.width p ≤ C*h)
    (room : capacity h C ≤ 2^(w*h))
    (limit : ((reserve C (power P T):ℝ)+1024)*(2:ℝ)^(u*logb 2 n) < ((2^(w*h):ℕ):ℝ)) :
    Run P T C h w (side (i*logb 2 n)) (side (j*logb 2 n)) (side (l*logb 2 n))
      hp r ((2:ℝ)^(u*logb 2 n)) := by
  have ht : 0 < power P T+3 := by omega
  refine ⟨Transition.roots bill,limit,?_,?_⟩
  case refine_2 =>
    have df := (volume (side_pos _) (side_pos _) (side_pos _) ht bill.1
      (scale_le ht i _) (scale_le ht l _) bill.2.1).1
    refine ⟨side_pos _,side_pos _,side_pos _,hr,hh,room,budget,fit,df,?_⟩
    dsimp only
    rw [Transition.root_side ht i,Transition.root_side ht j,Transition.root_side ht l]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) bill.2.1 (power P T+3)).trans
    rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    exact le_of_eq (by congr 1;field_simp)
  rw [Transition.root_side ht i,Transition.root_side ht j,Transition.root_side ht l]
  have le : factor C (power P T) ≤ reserve C (power P T) := by
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have price : (factor C (power P T):ℝ)+1024 ≤ (reserve C (power P T):ℝ)+1024 :=
    add_le_add (Nat.cast_le.mpr le) le_rfl
  exact realize hp hr bill hh budget fit room
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right price (by positivity)) limit)

theorem Run.price {z : ℝ} {hp : 2 ≤ p} (run : Run P T C h w d e f hp r z)
    (hz : 0 ≤ z) :
    (rootTime d e f (power P T+3):ℝ) + factor C (power P T)*z ≤ full C (power P T)*z ∧
    ∀ j ∈ [d,e,f], (seek j (power P T+3) j 0).peak < 2^(w*h) := by
  obtain ⟨roots,room,_⟩ := run
  constructor
  · rw [full,Nat.cast_add (factor _ _),add_mul,add_comm]
    exact add_le_add le_rfl roots.price
  · intro j hj
    apply Nat.cast_lt (α:=ℝ) |>.mp
    refine (roots.peak j hj).trans_lt (lt_of_le_of_lt ?_ room)
    apply mul_le_mul_of_nonneg_right _ hz
    have h : 2^(power P T+3) ≤ reserve C (power P T) := Nat.le_add_left ..
    exact (Nat.cast_le.mpr h).trans (le_add_of_nonneg_right (by norm_num))

end ThinMatmul.Aspect.Mesh.Field
