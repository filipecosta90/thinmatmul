import TowerDigit

/-! Executable structure constants and root coordinates. Each query
uses integer arithmetic on the factor list and three or fewer indices. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ThinMatmul.IntegralAlgebra.Digits
open Fourier (Order rank)
variable {M : ℕ}

private theorem pos (l : List Order) : 0 < rank l := (A l).D.pos

def tensor : (l : List Order) → Fin (rank l) → Fin (rank l) → Fin (rank l) → ℤ
  | [], _, _, _ => 1
  | q::l, i, j, k =>
    signed q (Copies.major (pos l) i).val
      ((Copies.major (pos l) j).val + (Copies.major (pos l) k).val) *
      tensor l (Copies.minor (pos l) i) (Copies.minor (pos l) j) (Copies.minor (pos l) k)

def variablePower (p : Order) : (l : List Order) → ℕ → Fin (rank l) → ℤ
  | [], _, _ => 1
  | q::l, e, i =>
    signed q (Copies.major (pos l) i).val (if p = q then e else 0) *
      variablePower p l (if p = q then 0 else e) (Copies.minor (pos l) i)

def power (l : List Order) (p : Fourier.Part l) (e : ℕ) : Fin (rank l) → ℤ :=
  variablePower p.q l (p.q.size / p.size * e)

private theorem top (q : Order) (l : List Order) (i : Fin (rank (q::l))) (e : ℕ)
    (v : (A l).E) :
    (A (q::l)).D.coord i ((Remainder q l).X^e * (Remainder q l).coordinates.embed v) =
      signed q (Copies.major (pos l) i).val e * (A l).D.coord (Copies.minor (pos l) i) v := by
  let D := (A l).D
  let r := Remainder q l
  let j : Fin r.degree := Copies.major D.pos i
  let k := Copies.minor D.pos i
  change D.coord k (r.coordinates.coord j (r.X^e*r.coordinates.embed v)) = _
  rw [r.coordinates.linear]
  exact reduce D k q j e v

private theorem shuffle {R : Type} [Lean.Grind.CommRing R] (a b c d : R) :
    a*b*(c*d) = a*c*(b*d) := by grind

theorem tensor_eq (l : List Order) (i j k : Fin (rank l)) :
    tensor l i j k = (A l).D.coord i ((A l).D.base j * (A l).D.base k) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    let D := (A l).D
    let r := Remainder q l
    rw [tensor,ih,← top]
    change (A (q::l)).D.coord i
      (r.X^((Copies.major D.pos j).val+(Copies.major D.pos k).val) *
       r.coordinates.embed (D.base (Copies.minor D.pos j) * D.base (Copies.minor D.pos k))) =
      (A (q::l)).D.coord i
      (r.X^(Copies.major D.pos j).val * r.coordinates.embed (D.base (Copies.minor D.pos j)) *
      (r.X^(Copies.major D.pos k).val * r.coordinates.embed (D.base (Copies.minor D.pos k))))
    rw [Lean.Grind.Semiring.pow_add,r.coordinates.mul,shuffle]

theorem variable_zero (p : Order) (l : List Order) (i : Fin (rank l)) :
    variablePower p l 0 i = (A l).D.coord i 1 := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [variablePower,ite_self]
    rw [ih,← top,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul,
      Copies.Coordinates.embed_one]
    rfl

theorem variable_eq (p : Order) (l : List Order) (h : p ∈ l) (e : ℕ) (i : Fin (rank l)) :
    variablePower p l e i = (A l).D.coord i ((A l).z p h ^ e) := by
  induction l with
  | nil => simp at h
  | cons q l ih =>
    let r := Remainder q l
    change _ = (A (q::l)).D.coord i ((if eq : p = q then r.X else
      r.coordinates.embed ((A l).z p ((List.mem_cons.mp h).resolve_left eq))) ^ e)
    rw [variablePower]
    by_cases he : p = q
    · erw [dite_eq_left he,ite_eq_left he,ite_eq_left he,variable_zero,← top,
        r.coordinates.embed_one,Lean.Grind.Semiring.mul_one]
    · erw [dite_eq_right he,ite_eq_right he,ite_eq_right he,
        ih ((List.mem_cons.mp h).resolve_left he),← top,Lean.Grind.Semiring.pow_zero,
        Lean.Grind.Semiring.one_mul,r.coordinates.embed_pow]

theorem power_eq (p : Part M) (e : ℕ) (i : Fin (rank (SmoothOrders.orders M))) :
    power (SmoothOrders.orders M) p e i = (tower M).D.coord i (root p ^ e) := by
  rw [power,variable_eq p.q _ p.chosen,Fourier.pow_mul]
  rfl

end ThinMatmul.IntegralAlgebra.Digits
