import OrderEuclid

/-! Form a linear combination for the gcd and reduce the coefficients
modulo one designated clearing multiplier. -/
namespace ThinMatmul.SmoothOrders.Select
open Finset
variable {ι : Type} [DecidableEq ι] (f : ι → ℕ)

def joint : List ι → ℕ × (ι → ℤ)
  | [] => (0,fun _ => 0)
  | i :: l =>
    let prev := joint l
    let t := solve (f i) prev.1
    (t.g,fun j => (if j = i then t.a else 0) + t.b*prev.2 j)

theorem joint_divides (l : List ι) : ∀ i ∈ l, (joint f l).1 ∣ f i := by
  induction l with
  | nil => simp
  | cons i l ih =>
    intro j h
    rw [joint]
    simp only [(solve_ok _ _).1]
    rcases List.mem_cons.mp h with rfl|m
    · exact Nat.gcd_dvd_left _ _
    exact (Nat.gcd_dvd_right _ _).trans (ih _ m)

variable [Fintype ι]

theorem joint_linear (l : List ι) :
    ∑ i, (f i:ℤ)*(joint f l).2 i = (joint f l).1 := by
  induction l with
  | nil => simp [joint]
  | cons j l ih =>
    rw [joint]
    simp only [mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    have h := (solve_ok (f j) (joint f l).1).2
    rw [← h,← ih,sum_mul]
    simp only [mul_comm,mul_left_comm]

omit [Fintype ι] in
theorem joint_one {l : List ι} (cover : ∀ i, i ∈ l)
    (escape : ∀ p : ℕ, p.Prime → ∃ i, ¬ p ∣ f i) : (joint f l).1 = 1 := by
  by_contra bad
  obtain ⟨i,hi⟩ := escape _ (Nat.minFac_prime bad)
  exact hi ((Nat.minFac_dvd _).trans (joint_divides f l i (cover i)))

def reduced (j : ι) (l : List ι) : ι → ℤ :=
  let c := (joint f l).2
  let a : ℤ := f j
  let k := ∑ i, (f i:ℤ)*(c i / a)
  fun i => c i % a + if i = j then k else 0

end ThinMatmul.SmoothOrders.Select
