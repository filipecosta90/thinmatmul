import TowerProducts

/-! Integer arithmetic traces for evaluating one entry. The charge for
an elementary integer operation is quadratic in the operand width.
Each trace stores the number of operations and largest magnitude.
Suffix ranks are recomputed at each level, so memoization is unnecessary.
The input is a list of prime powers, with each exponent given as an integer. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ThinMatmul.IntegralAlgebra.Digits
open Fourier (Order rank common)

structure Meter where
  steps : ℕ
  peak : ℕ

def Meter.thenDo (a b : Meter) : Meter := ⟨a.steps + b.steps, max a.peak b.peak⟩
scoped infixl:65 " ⋄ " => Meter.thenDo

def Meter.bill (a : Meter) := a.steps * (a.peak.log2 + 2)^2

variable {M : ℕ}

/-- Repeated multiplication, counting the initialization as well. -/
def repeatMul (p : ℕ) : ℕ → ℕ × Meter
  | 0 => (1,⟨1,1⟩)
  | a+1 =>
    let t := repeatMul p a
    let u := t.1 * p
    (u,t.2 ⋄ ⟨1,max p u⟩)

theorem repeat_spec (p : ℕ) (hp : 1 ≤ p) (a : ℕ) :
    (repeatMul p a).1 = p ^ a ∧ (repeatMul p a).2.steps = a+1 ∧
    (repeatMul p a).2.peak ≤ p^a := by
  induction a with
  | zero => simp [repeatMul]
  | succ a ih =>
    have h := Nat.pow_le_pow_right hp (Nat.le_succ a)
    have hl := Nat.pow_le_pow_right hp (show 1 ≤ a+1 by omega)
    rw [pow_one] at hl
    simp only [repeatMul, Meter.thenDo, ih.1, ih.2.1,max_le_iff]
    exact ⟨pow_succ p a |>.symm, trivial, ih.2.2.trans h, hl, le_of_eq (pow_succ p a).symm⟩

structure Head where
  size : ℕ
  stride : ℕ
  degree : ℕ
  meter : Meter

def prepare (q : Order) : Head :=
  let z := repeatMul q.p q.a
  let s := z.1 / q.p
  let d := s*(q.p-1)
  ⟨z.1,s,d,z.2 ⋄ ⟨5,max (max q.p q.a) (max s d)⟩⟩

theorem exponents (q : Order) : q.p ≤ q.size ∧ q.a ≤ q.size := by
  have h := Nat.pow_le_pow_right q.prime_pos q.pos
  rw [pow_one] at h
  exact ⟨h,(Nat.lt_two_pow_self (n:=q.a)).le.trans (Nat.pow_le_pow_left q.prime.1 _)⟩

theorem prepared (q : Order) :
    (prepare q).size = q.size ∧ (prepare q).stride = q.stride ∧
    (prepare q).degree = q.degree ∧ (prepare q).meter.steps = q.a+6 ∧
    (prepare q).meter.peak ≤ q.size := by
  obtain ⟨a,b,c⟩ := repeat_spec q.p q.prime_pos q.a
  simp only [prepare,Meter.thenDo,a,b,max_le_iff]
  exact ⟨rfl,rfl,rfl,trivial,c,exponents q,Nat.div_le_self _ _,q.degree_le⟩

theorem common_pos (l : List Order) : 0 < common l :=
  Nat.lt_of_lt_of_le (A l).D.pos (Fourier.rank_le l)

theorem order_bound {l : List Order} (small : common l ≤ M)
    (p : Order) (hp : p ∈ l) : p.size ≤ M :=
  (Nat.le_of_dvd (common_pos l) (Fourier.order_dvd p hp)).trans small

theorem tail_bound {q : Order} {l : List Order} (small : common (q::l) ≤ M) :
    common l ≤ M :=
  (Nat.le_mul_of_pos_left _ q.size_pos).trans small

theorem length_bound (l : List Order) : l.length + 1 ≤ common l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons q l ih =>
    have le : 2 ≤ q.size := Nat.le_trans q.prime.1 (exponents q).1
    change l.length + 1 + 1 ≤ q.size * common l
    exact le_trans (by omega) (Nat.mul_le_mul_right (common l) le)

/-- Read and multiply degrees in the suffix. -/
def suffix : List Order → ℕ × Meter
  | [] => (1,⟨1,1⟩)
  | q::l =>
    let h := prepare q
    let t := suffix l
    let r := h.degree * t.1
    (r,h.meter ⋄ t.2 ⋄ ⟨2,r⟩)

theorem suffix_spec (l : List Order) (small : common l ≤ M) :
    (suffix l).1 = rank l ∧ (suffix l).2.steps ≤ 1 + l.length * (M+8) ∧
    (suffix l).2.peak ≤ M := by
  induction l with
  | nil => exact ⟨rfl,by simp [suffix],small⟩
  | cons q l ih =>
    obtain ⟨a,b,c⟩ := ih (tail_bound small)
    obtain ⟨_,_,d,e,f⟩ := prepared q
    have hm := order_bound small q List.mem_cons_self
    have ha := (exponents q).2.trans hm
    simp only [suffix,Meter.thenDo,d,a,e,List.length_cons,Nat.succ_mul,max_le_iff]
    exact ⟨rfl,by omega,⟨f.trans hm,c⟩,(Fourier.rank_le _).trans small⟩

end ThinMatmul.IntegralAlgebra.Digits
