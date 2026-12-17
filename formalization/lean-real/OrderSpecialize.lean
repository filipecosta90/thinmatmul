import IntegralAlgebra
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Specialize the integral algebra by evaluating each monic extension
at a complex root of the same prime-power relation. -/
namespace ThinMatmul.IntegralAlgebra
open Panel

noncomputable section
namespace Specialize

theorem complex_root (q : Fourier.Order) :
    ∃ z : ℂ, Fourier.geom (z ^ q.stride) q.p = 0 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / q.size)
  have ord (j : ℕ) : z^j = 1 ↔ q.size ∣ j := by
    unfold z
    rw [← Complex.exp_nat_mul, ← mul_div_assoc, mul_comm (j : ℂ)]
    exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff q.size_pos.ne'
  have ne : z^q.stride ≠ 1 := by
    intro eq
    have lt : q.stride < q.size := by
      simpa only [Nat.mul_one,q.split] using Nat.mul_lt_mul_of_pos_left q.prime.1 q.stride_pos
    exact (Nat.not_le.mpr lt) (Nat.le_of_dvd q.stride_pos ((ord _).mp eq))
  have h := Fourier.telescope (z^q.stride) q.p
  rw [← pow_mul, q.split, (ord _).mpr (dvd_refl _), sub_self] at h
  exact ⟨z,(mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne)⟩

variable {R : Type} [Lean.Grind.CommRing R]
variable (r : Monic.Rule R) (f : Copies.Hom R ℂ) (z : ℂ)

def eval (x : r.E) : ℂ :=
  total (List.finRange r.degree) (fun i => z^i.val * f.map (x.val i))

theorem eval_add (x y : r.E) : eval r f z (x+y) = eval r f z x + eval r f z y := by
  simp only [eval,r.add_val,f.add,mul_add,total_add]

theorem eval_const (x : r.E) (c : R) :
    eval r f z (x*r.const c) = eval r f z x * f.map c := by
  unfold eval
  rw [through_total _ _ (fun t => t * f.map c) (fun _ _ => add_mul ..)]
  simp only [r.const_val,f.mul,mul_assoc]

theorem eval_small (j : ℕ) (hj : j < r.degree) :
    eval r f z (r.X ^ j) = z ^ j := by
  let i : Fin r.degree := ⟨j,hj⟩
  refine Eq.trans ?_ ((total_delta _ (List.nodup_finRange _) i (z^j)).trans
    (ite_eq_left (List.mem_finRange _)))
  apply total_congr
  intro k _
  change z^k.val * f.map ((r.X ^ i.val).val k) = _
  rw [r.X_small]
  by_cases e : i = k
  · subst k
    simp [Monic.Rule.basis,f.one,i]
  · simp [Monic.Rule.basis,e,f.zero]

theorem eval_one : eval r f z 1 = 1 := by
  simpa only [Lean.Grind.Semiring.pow_zero,pow_zero] using eval_small r f z 0 r.pos

theorem eval_top (q : Fourier.Order) (hz : Fourier.geom (z ^ q.stride) q.p = 0) :
    let s := q.relation R
    eval s f z (s.X ^ s.degree) = z ^ s.degree := by
  let s := q.relation R
  have split {S : Type} [Lean.Grind.CommRing S] (x : S)
      (e : Fourier.geom (x ^ q.stride) q.p = 0) :
      Fourier.geom (x ^ q.stride) (q.p-1) + x ^ q.degree = 0 := by
    have h := Fourier.geom_add (x ^ q.stride) (q.p-1) 1
    rw [Nat.sub_add_cancel q.prime_pos,e,Fourier.geom_one,Lean.Grind.Semiring.mul_one,
      ← Fourier.pow_mul] at h
    exact h.symm
  have h := split s.X q.vanishes
  have zero : eval s f z 0 = 0 := by simp only [eval,s.zero_val,f.zero,mul_zero,total_zero]
  have low : eval s f z (Fourier.geom (s.X^q.stride) (q.p-1)) =
      Fourier.geom (z^q.stride) (q.p-1) := by
    unfold Fourier.geom
    rw [through_total _ _ _ (eval_add s f z)]
    apply total_congr
    intro i hi
    rw [← Fourier.pow_mul,← pow_mul]
    exact eval_small s f z _ (Nat.mul_lt_mul_of_pos_left (List.mem_range.mp hi) q.stride_pos)
  change eval s f z (s.X ^ q.degree) = z ^ q.degree
  apply add_left_cancel (a := Fourier.geom (z^q.stride) (q.p-1))
  rw [split z hz,← low,← eval_add,h,zero]

private theorem step (x y : r.E) (v : ℂ)
    (h : ∀ j < r.degree, eval r f z (r.X ^ j * y) = z ^ j * v) :
    eval r f z (x * y) = eval r f z x * v := by
  have add (a b : r.E) :
      eval r f z ((a+b)*y) = eval r f z (a*y) + eval r f z (b*y) := by
    rw [Lean.Grind.Semiring.right_distrib,eval_add]
  have he := through_total (List.finRange r.degree)
    (fun i => r.X ^ i.val * r.const (x.val i)) (fun a => eval r f z (a*y)) add
  rw [r.expand] at he
  rw [he]
  unfold eval
  rw [through_total _ _ (fun t => t * v) (fun _ _ => add_mul ..)]
  apply total_congr
  intro i _
  change eval r f z (r.X^i.val * r.const (x.val i) * y) = _
  rw [Lean.Grind.Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm _ y,
      ← Lean.Grind.Semiring.mul_assoc,eval_const,h _ i.isLt]
  ring

theorem eval_mul (top : eval r f z (r.X ^ r.degree) = z ^ r.degree) (x y : r.E) :
    eval r f z (x * y) = eval r f z x * eval r f z y := by
  have shift (u : r.E) : eval r f z (u*r.X) = eval r f z u * z := by
    apply step
    intro j hj
    rw [← Lean.Grind.Semiring.pow_succ,← pow_succ]
    rcases (Nat.succ_le_of_lt hj).eq_or_lt with e|e
    · rw [show j+1 = r.degree from e,top]
    · exact eval_small r f z _ e
  apply step
  intro j hj
  clear hj
  induction j with
  | zero => rw [Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul,pow_zero,one_mul]
  | succ j ih =>
    rw [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.mul_assoc,
      Lean.Grind.CommSemiring.mul_comm r.X,← Lean.Grind.Semiring.mul_assoc,
      shift,ih,pow_succ]
    ring

theorem tower_hom (l : List Fourier.Order) :
    Nonempty (Copies.Hom (Fourier.Algebra.make ℤ l).E ℂ) := by
  induction l with
  | nil =>
    change Nonempty (Copies.Hom ℤ ℂ)
    exact ⟨⟨(fun i => (i : ℂ)), Int.cast_one, Int.cast_add, Int.cast_mul⟩⟩
  | cons q l ih =>
    obtain ⟨g⟩ := ih
    obtain ⟨w,hw⟩ := complex_root q
    let s := q.relation (Fourier.Algebra.make ℤ l).E
    change Nonempty (Copies.Hom s.E ℂ)
    exact ⟨⟨eval s g w, eval_one s g w, eval_add s g w, eval_mul s g w (eval_top g w q hw)⟩⟩

end Specialize

/-- The integer algebra of common order m specializes to the complex numbers. -/
theorem specialization (m : ℕ) : Nonempty (Copies.Hom (E m) ℂ) :=
  Specialize.tower_hom _

end
end ThinMatmul.IntegralAlgebra
