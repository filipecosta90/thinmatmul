import UniformShapeLauncher
/-! Keep the actual image produced by the compiler in the price estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Transition
open WordRAM Straight Real
variable {a b c C h W k t d e f : ℕ} {P : ParserCharge} {T : Tariff} {z : ℝ}
variable {U : Type} [AddCommGroup U] {l : List (Digit U)}

def ticket (P : ParserCharge) (T : Tariff) (Q : Built a b c) :=
  let fee := Mesh.charge P T a b c
  Q.charge fee fee

theorem naming (P : ParserCharge) (T : Tariff)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (Q : Built a b c) :
    Q.emit.width a b c ≤ Q.P.work ∧
    ticket P T Q ≤ rootPrice (power P T) * Q.P.work^(power P T+3) := by
  have ar : area a b c ≤ Q.P.work := (all_areas Q.valid ha hb hc).trans
    (by unfold Bilinear.work;omega)
  have price : Q.emit.width a b c ≤ Q.P.work := by
    rw [Q.width]; exact max_le le_rfl ar
  have outer : a*c ≤ Q.P.work := (le_max_right _ _).trans ar
  have inner : b ≤ Q.P.work := (Nat.le_mul_of_pos_left b ha).trans
    ((le_max_left ..).trans ((le_max_left ..).trans ar))
  have pos := (Nat.mul_pos ha hc).trans_le outer
  have cost : Mesh.charge P T a b c ≤ 4^power P T * Q.P.work^power P T := by
    rw [←mul_pow]
    exact (affordable P T ha hb hc).trans (Nat.pow_le_pow_left (by omega) _)
  exact ⟨price,Q.polynomial (D:=1) (by simpa using price) pos cost cost⟩

theorem on_chip (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hh : 0<h) (budget : 2^(16*h) ≤ d*f)
    (hs : 0<lengthBits 0 l) (fit : lengthBits 0 l ≤ C*h)
    (row : d ≤ a^(power P T+3)) (col : f ≤ c^(power P T+3))
    (Q : Built a b c) (work : (Q.P.work:ℝ)^(power P T+3) ≤ z)
    {p : Chip (2*C)} (fast : p.Small h) :
    ((ticket P T Q + Q.emit.elapsed p h 1 l.length a b c (power P T+3):ℕ):ℝ)
      ≤ rate C (power P T)*z := by
  obtain ⟨price,fee⟩ := naming P T ha hb hc Q
  have bill := power_cost hh budget hs fit row col fast price fee
  apply le_trans (Nat.cast_le.mpr bill)
  rw [Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left work (Nat.cast_nonneg _)

structure Proof (P : ParserCharge) (T : Tariff) (C h W d e f : ℕ) (z : ℝ) : Prop where
  left : 0<d
  mid : 0<e
  right : 0<f
  size : ((d*f:ℕ):ℝ) ≤ z
  hh : 0<h
  budget : 2^(16*h) ≤ d*f
  room : capacity h C ≤ W
  cover : Cover C (power P T) W d e f z
  work : let t := power P T+3
         let Q := Mesh.build (root d t) (root e t) (root f t)
         (Q.P.work:ℝ)^t ≤ z

theorem root_positive {j : ℕ} (hj : 0<j) (ht : 0<t) : 0<root j t := by
  by_contra! ne
  have pos := hj.trans_le (root_ok hj ht).1
  rw [Nat.eq_zero_of_le_zero ne,zero_pow ht.ne'] at pos
  omega

end ThinMatmul.Aspect.Mesh.Transition
