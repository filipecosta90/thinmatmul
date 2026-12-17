import IntegralHeight

/-! Signed one-variable reduction. Once the exponent is taken modulo
the prime power, a high monomial has coefficient −1 precisely in one
congruence class modulo the stride. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ThinMatmul.IntegralAlgebra.Digits
open Fourier (Order)
open ThinMatmul.Panel
variable {R : Type} [Lean.Grind.CommRing R] {a : ℕ}

def signed (q : Order) (i e : ℕ) : ℤ :=
  let v := e % q.size
  if v < q.degree then
    if v = i then 1 else 0
  else
    if i % q.stride = v - q.degree then -1 else 0

private theorem match_sum (q : Order) (i : Fin q.degree) (t : ℕ) (ht : t < q.stride) :
    total (List.range (q.p-1)) (fun j =>
      if q.stride*j + t = i.val then (1:R) else 0) =
      if i.val % q.stride = t then 1 else 0 := by
  by_cases h : i.val % q.stride = t
  · rw [ite_eq_left h]
    let k := i.val / q.stride
    have hk : k ∈ List.range (q.p-1) := List.mem_range.mpr
      ((Nat.div_lt_iff_lt_mul q.stride_pos).mpr ((Nat.mul_comm ..) ▸ i.isLt))
    have eq : q.stride*k + t = i.val := by rw [← h, add_comm]; exact Nat.mod_add_div _ _
    refine Eq.trans ?_ ((total_delta _ List.nodup_range k (1:R)).trans (ite_eq_left hk))
    apply total_congr
    intro j _
    have e : q.stride*j + t = i.val ↔ k = j := by
      rw [← eq,Nat.add_right_cancel_iff,Nat.mul_right_inj q.stride_pos.ne',eq_comm]
    simp only [e]
  · rw [ite_eq_right h]
    refine Eq.trans ?_ (total_zero (List.range (q.p-1)))
    apply total_congr
    intro j _
    exact ite_eq_right fun e => h (by rw [← e, Nat.mul_add_mod,Nat.mod_eq_of_lt ht])

theorem reduce (D : Copies.Coordinates ℤ R a) (k : Fin a)
    (q : Order) (i : Fin (q.relation R).degree) (e : ℕ) (y : R) :
    D.coord k ((((q.relation R).X ^ e).val i)*y) = signed q i.val e * D.coord k y := by
  let r := q.relation R
  have small (s : ℕ) (h : s < q.degree) :
      (r.X ^ s).val i = if s = i.val then 1 else 0 := by
    rw [r.X_small ⟨s,h⟩]
    simp [Monic.Rule.basis,Fin.ext_iff]
  have ord : r.X ^ q.size = 1 := (q.root (K := R)).order
  change D.coord k (((r.X ^ e).val i)*y) = _
  rw [Fourier.periodic ord,signed]
  have hn := Nat.mod_lt e q.size_pos
  generalize e % q.size = m at *
  by_cases low : m < q.degree
  · rw [small _ low]
    simp only [low,↓reduceIte]
    split <;> simp only [Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.zero_mul,coord_zero]
  let t := m-q.degree
  have bound : t < q.stride := by unfold t; have := q.degree_eq; omega
  have eq : q.stride*(q.p-1)+t = m :=
    Nat.add_sub_of_le (Nat.le_of_not_lt low)
  have rel := Fourier.geom_add (r.X ^ q.stride) (q.p-1) 1
  rw [Nat.sub_add_cancel q.prime_pos,Fourier.geom_one,Lean.Grind.Semiring.mul_one,
    ← Fourier.pow_mul,show Fourier.geom (r.X ^ q.stride) q.p = 0 from q.vanishes] at rel
  have step := congrArg (fun x => (x*r.X^t).val i) rel
  rw [Lean.Grind.Semiring.zero_mul,r.zero_val,Lean.Grind.Semiring.right_distrib,
    ← Lean.Grind.Semiring.pow_add,eq,r.add_val,Fourier.geom,
    through_total _ _ (fun y => y * r.X^t) (fun a b => Lean.Grind.Semiring.right_distrib a b _),
    r.val_total] at step
  have low_eq : total (List.range (q.p-1)) (fun j => ((r.X^q.stride)^j * r.X^t).val i) =
      total (List.range (q.p-1)) (fun j => if q.stride*j+t = i.val then (1:R) else 0) := by
    apply total_congr
    intro j hj
    have h := Nat.mul_le_mul_left q.stride (List.mem_range.mp hj)
    rw [Nat.mul_succ] at h
    rw [← Fourier.pow_mul,← Lean.Grind.Semiring.pow_add,small]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left bound _) h
  rw [low_eq, match_sum q i t bound] at step
  simp only [low,↓reduceIte]
  by_cases test : i.val % q.stride = t
  · rw [ite_eq_left test] at step
    have val : (r.X ^ m).val i * y = -y := by grind
    rw [val,ite_eq_left test,coord_neg,neg_one_mul]
  · rw [ite_eq_right test] at step
    have val : (r.X ^ m).val i * y = 0 := by grind
    rw [val,ite_eq_right test,coord_zero,zero_mul]

end ThinMatmul.IntegralAlgebra.Digits
