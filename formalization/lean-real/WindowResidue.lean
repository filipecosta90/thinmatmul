import IntegralAlgebra

/-! The integer modulus M*B+1 is a unit relative to the denominator M.
Only the final integral answer needs a height bound. All the congruences
in the localized algebra allow denominators of arbitrary degree. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500
namespace ThinMatmul.IntegralAlgebra.Residue
open IntegralLayers
attribute [local instance] Lean.Grind.Semiring.natCast
variable {M B : ℕ} {hm : 0 < M}

def Cong (B : ℕ) (x y : K hm) : Prop :=
  ∃ z : K hm, x - y = ((M * B + 1 : ℕ) : K hm) * z

namespace Cong
variable {x y z u : K hm}

@[refl] theorem refl (B : ℕ) (x : K hm) : Cong B x x :=
  ⟨0,by grind⟩

theorem of_eq (B : ℕ) (h : x = y) : Cong B x y := h ▸ refl B x

@[symm] theorem symm (h : Cong B x y) : Cong B y x := by
  obtain ⟨c,hc⟩ := h
  exact ⟨-c,by grind⟩

@[trans] theorem trans (h : Cong B x y) (e : Cong B y z) : Cong B x z := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := e
  exact ⟨c+d,by grind⟩

theorem add (h : Cong B x y) (e : Cong B z u) : Cong B (x+z) (y+u) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := e
  exact ⟨c+d,by grind⟩

theorem neg (h : Cong B x y) : Cong B (-x) (-y) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨-c,by grind⟩

theorem sub (h : Cong B x y) (e : Cong B z u) : Cong B (x-z) (y-u) := by
  rw [Lean.Grind.Ring.sub_eq_add_neg,Lean.Grind.Ring.sub_eq_add_neg]
  exact h.add e.neg

theorem mul (h : Cong B x y) (e : Cong B z u) : Cong B (x*z) (y*u) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := e
  refine ⟨c*z+y*d,?_⟩
  rw [Lean.Grind.Semiring.left_distrib,← Lean.Grind.Semiring.mul_assoc,← hc,
    Lean.Grind.CommSemiring.mul_comm y d,← Lean.Grind.Semiring.mul_assoc,← hd]
  grind

theorem pow (h : Cong B x y) (k : ℕ) : Cong B (x^k) (y^k) := by
  induction k with
  | zero => rw [Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.pow_zero]
  | succ k ih => rw [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_succ];exact ih.mul h

end Cong

theorem inverse (hm : 0 < M) (B : ℕ) :
    Cong B (extension hm).c (-(B:K hm)) := by
  refine ⟨(extension hm).c,?_⟩
  rw [Lean.Grind.Semiring.natCast_succ,Lean.Grind.Semiring.natCast_mul,
    Lean.Grind.CommSemiring.mul_comm _ (extension hm).c,
    Lean.Grind.Semiring.left_distrib,← Lean.Grind.Semiring.mul_assoc,unit]
  grind

theorem map_zero (hm : 0 < M) : (extension hm).h.map 0 = 0 := by
  have h := (extension hm).h.add 0 0
  rw [Lean.Grind.Semiring.add_zero] at h
  grind

theorem map_neg (hm : 0 < M) (x : E M) :
    (extension hm).h.map (-x) = -((extension hm).h.map x) := by
  have h := (extension hm).h.add (-x) x
  rw [show -x + x = 0 by grind,map_zero] at h
  grind

theorem map_neg_nat (hm : 0 < M) (B : ℕ) :
    (extension hm).h.map ((tower M).D.embed (-(B:ℤ))) = -(B:K hm) := by
  have eq : (tower M).D.embed (-(B:ℤ)) = -(B:E M) := by
    have h := (tower M).D.embed_add (-(B:ℤ)) B
    rw [neg_add_cancel,(tower M).D.embed_zero,(tower M).D.embed_nat] at h
    grind
  rw [eq,map_neg,FourierPower.cast]

theorem lift (hm : 0 < M) (B : ℕ) {x y : E M}
    (h : ∃ z : E M, x-y = ((M*B+1:ℕ):E M)*z) :
    Cong B ((extension hm).h.map x) ((extension hm).h.map y) := by
  obtain ⟨z,hz⟩ := h
  have e : x = y + ((M*B+1:ℕ):E M)*z := by grind
  refine ⟨(extension hm).h.map z,?_⟩
  rw [e,(extension hm).h.add,(extension hm).h.mul,FourierPower.cast]
  grind

private theorem clear_cong (hm : 0 < M) {x y : E M}
    (h : Cong B ((extension hm).h.map x) ((extension hm).h.map y)) :
    ∃ (k : ℕ) (a : E M), x * (M:E M)^k =
      y * (M:E M)^k + a * ((M*B+1:ℕ):E M) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨k,a,ha⟩ := numerator (M:E M) (regular (tower M).D hm) z
  change z * (extension hm).h.map ((M:E M)^k) = (extension hm).h.map a at ha
  refine ⟨k,a,(extension hm).inj ?_⟩
  rw [(extension hm).h.mul,(extension hm).h.add,(extension hm).h.mul,
    (extension hm).h.mul,FourierPower.cast,← ha]
  have e : (extension hm).h.map x =
      (extension hm).h.map y + ((M*B+1:ℕ):K hm)*z := by grind
  rw [e,Lean.Grind.Semiring.right_distrib]
  grind

theorem separated (M B : ℕ) :
    IsCoprime ((M*B+1:ℕ):ℤ) (M:ℤ) := by
  refine ⟨1,-(B:ℤ),?_⟩
  push_cast;ring

theorem Cong.coeff {x y : E M}
    (h : Cong B ((extension hm).h.map x) ((extension hm).h.map y))
    (i : Fin (Fourier.rank (SmoothOrders.orders M))) :
    ((M*B+1:ℕ):ℤ) ∣ (tower M).D.coord i x - (tower M).D.coord i y := by
  obtain ⟨k,a,ha⟩ := clear_cong hm h
  let D := (tower M).D
  have e := congrArg (D.coord i) ha
  rw [← D.embed_nat M,← D.embed_pow,← D.embed_nat (M*B+1),D.add,
    D.linear,D.linear,D.linear] at e
  apply ((separated M B).pow_right (n:=k)).dvd_of_dvd_mul_right
  refine ⟨D.coord i a,?_⟩
  rw [sub_mul,e,add_sub_cancel_left,mul_comm]

def signed (q : ℕ) (z : ℤ) :=
  let r := z % (q:ℤ)
  if 2*r ≤ (q:ℤ) then r else r - (q:ℤ)

theorem signed_eq {x y : ℤ} {q : ℕ} (h : (q:ℤ) ∣ x-y) (small : 2*x.natAbs < q) :
    signed q y = x := by
  have e : y % (q:ℤ) = x % (q:ℤ) := Int.modEq_iff_dvd.mpr h
  dsimp only [signed]
  rw [e]
  by_cases hx : 0 ≤ x
  · rw [Int.emod_eq_of_lt hx (by omega)]
    split <;> omega
  · rw [← Int.add_emod_right x (q:ℤ),Int.emod_eq_of_lt (by omega) (by omega)]
    split <;> omega

theorem Cong.recover {x y : E M}
    (h : Cong B ((extension hm).h.map x) ((extension hm).h.map y))
    (i : Fin (Fourier.rank (SmoothOrders.orders M)))
    (small : 2*((tower M).D.coord i x).natAbs < M*B+1) :
    signed (M*B+1) ((tower M).D.coord i y) = (tower M).D.coord i x :=
  signed_eq (h.coeff i) small

end ThinMatmul.IntegralAlgebra.Residue
