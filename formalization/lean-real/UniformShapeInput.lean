import UniformShapeCover
/-! Public tape predicates depend on integer dimensions, a fixed tariff,
and the supplied digit layout or integer bound. The real argument z is
only used for comparison with the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Transition
open Real Filter WordRAM Straight
variable {C h W k t d e f n w H : ℕ} {M A B ε x z u : ℝ} {P : ParserCharge} {T : Tariff}
variable {U : Type} [AddCommGroup U] {l : List (Digit U)}

def RingTape (P : ParserCharge) (T : Tariff) (C h W d e f : ℕ) (l : List (Digit U)) (z : ℝ) :=
  let k := power P T
  let t := k+3
  let a := root d t
  let b := root e t
  let c := root f t
  Cover C k W d e f z ∧ Ran C h d e f k l (Mesh.build a b c).P (Mesh.charge P T a b c) W z

def SignedTape (P : ParserCharge) (T : Tariff) (C h W d e f H : ℕ) (z : ℝ) :=
  let k := power P T
  let t := k+3
  let a := root d t
  let b := root e t
  let c := root f t
  Cover C k W d e f z ∧ Exact C h d e f k H (Mesh.build a b c).P (Mesh.charge P T a b c) W z

theorem inner_root (ht : 0<t) (he : 0<e) (hx : 0<x) :
    root e t = side ((logb 2 e/x)*(x/t)) := by
  simpa only [middle he hx] using root_side ht (logb 2 e/x) x

theorem packed_input (hx : 0<x) (he : 0<e)
    (cover : Cover C (power P T) W (side (A*x)) e (side (B*x)) ((2:ℝ)^(u*x)))
    (out : Packed P T C h W A B x u e l) :
    RingTape P T C h W (side (A*x)) e (side (B*x)) l ((2:ℝ)^(u*x)) := by
  have ht : 0 < power P T+3 := by omega
  refine ⟨cover,?_⟩
  rw [root_side ht A x,inner_root ht he hx,root_side ht B x]
  exact out

theorem signed_input (hx : 0<x) (he : 0<e)
    (cover : Cover C (power P T) W (side (A*x)) e (side (B*x)) ((2:ℝ)^(u*x)))
    (out : Integer P T C h W A B x u e H) :
    SignedTape P T C h W (side (A*x)) e (side (B*x)) H ((2:ℝ)^(u*x)) := by
  have ht : 0 < power P T+3 := by omega
  refine ⟨cover,?_⟩
  rw [root_side ht A x,inner_root ht he hx,root_side ht B x]
  exact out

noncomputable def amount (M : ℝ) (n : ℕ) :=
  (2:ℝ)^(error M (logb 2 n)*logb 2 n)

theorem Room.packed (r : Room P T C w n M)
    (ha : 0<A) (hb : 0<B) (ab : A+B=2) (hp : 0<ε) (cap : ε≤A*B/2)
    (he : 0<e) (le : (e:ℝ) ≤ (n:ℝ)^(A*B/2-ε))
    (valid : Valid l) (hs : 0<lengthBits 0 l) (fit : lengthBits 0 l ≤ C*cut 1 n) :
    RingTape P T C (cut 1 n) (2^(w*cut 1 n)) ⌈(n:ℝ)^A⌉₊ e ⌈(n:ℝ)^B⌉₊ l (amount M n) := by
  have bill := r.pay _ _ _ ha hb ab hp cap e he le
  have hx := logb_pos (by norm_num : (1:ℝ)<2) r.big
  have budget := r.budget A B ab
  have use := Transition.packed bill hx he r.hh budget hs fit valid r.room
    (r.charge (rate_le ..))
  have tap := packed_input hx he (paid_cover bill hx he r.limit) use
  have nn := zero_lt_one.trans r.big
  rw [side_eq nn,side_eq nn] at tap
  exact tap

theorem Room.signed (r : Room P T (3*C+2) w n M)
    (ha : 0<A) (hb : 0<B) (ab : A+B=2) (hp : 0<ε) (cap : ε≤A*B/2)
    (he : 0<e) (le : (e:ℝ) ≤ (n:ℝ)^(A*B/2-ε))
    (small : e ≤ 2^(C*cut 1 n)) (size : H ≤ 2^(C*cut 1 n)) :
    SignedTape P T (3*C+2) (cut 1 n) (2^(w*cut 1 n))
      ⌈(n:ℝ)^A⌉₊ e ⌈(n:ℝ)^B⌉₊ H (amount M n) := by
  have bill := r.pay _ _ _ ha hb ab hp cap e he le
  have hx := logb_pos (by norm_num : (1:ℝ)<2) r.big
  have nn := zero_lt_one.trans r.big
  have budget := r.budget A B ab
  obtain ⟨left,right⟩ := fits ha hb ab hx hp.le he (le.trans_eq (scale nn _).symm)
  have use := Transition.signed bill hx he r.hh budget small size left right r.room
    (r.charge (intRate_le ..))
  have tap := signed_input hx he (paid_cover bill hx he r.limit) use
  rw [side_eq nn,side_eq nn] at tap
  exact tap

end ThinMatmul.Aspect.Mesh.Transition
