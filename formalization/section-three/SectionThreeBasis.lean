import BorderVandermonde
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Hom.Basic

/-! The Vandermonde perturbation in Section 3. Fraction-free elimination
pivots in increasing index order. Strict inequalities of degrees keep
every pivot nonzero, without choosing a large enough ground field. -/
set_option autoImplicit false
namespace ThinMatmul.SectionThree
open Polynomial
variable {K : Type} [Field K] {R m n D : ℕ}

/-- An entry of a Schur complement costs at most twice the input degree.
On the return through that pivot the original degree is added once. -/
def height : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, t => height k (t+t) + t

def width (R m D : ℕ) := D+1+R*m

/-- A bound for the orders, factors and all scaled rows. -/
noncomputable def basisBound (R m D : ℕ) : ℕ :=
  let g := height m (width R m D)
  Fintype.card (Fin m ↪o Fin R) * (g+g) + g + width R m D

private theorem mul_bound {x y : K[X]} {u v : ℕ} (hx : x.natDegree ≤ u)
    (hy : y.natDegree ≤ v) : (x*y).natDegree ≤ u+v :=
  natDegree_mul_le.trans (Nat.add_le_add hx hy)

private theorem diff_bound {x y : K[X]} (hx : x.natDegree ≤ D)
    (hy : y.natDegree ≤ D) : (x-y).natDegree ≤ D :=
  (natDegree_sub_le x y).trans (max_le hx hy)


/-- Each two-by-two minor has a unique diagonal term of larger degree. -/
def Pivots (A : Fin n → Fin n → K[X]) : Prop :=
  (∀ i j, A i j ≠ 0) ∧
  ∀ i k j l, i < k → j < l →
    (A i l).natDegree + (A k j).natDegree < (A i j).natDegree + (A k l).natDegree

/-- A single perturbation gives the pivot condition for every increasing
selection of m rows and preserves each coefficient through degree h. -/
theorem perturb (A : Fin R → Fin m → K[X]) {h : ℕ} (hh : h ≤ D)
    (hA : ∀ i j, (A i j).natDegree ≤ D) :
    ∃ B : Fin R → Fin m → K[X], (∀ i j, Border.Agree (h+1) (B i j) (A i j)) ∧
      (∀ i j, (B i j).natDegree ≤ width R m D) ∧
      ∀ S : Fin m ↪o Fin R, Pivots (fun i => B (S i)) := by
  let B := fun (i : Fin R) (j : Fin m) => A i j + X^(D+1+i.val*j.val)
  have deg (i : Fin R) (j : Fin m) : (B i j).natDegree = D+1+i.val*j.val := by
    have bound := hA i j
    refine (natDegree_add_eq_right_of_natDegree_lt ?_).trans (natDegree_X_pow _)
    rw [natDegree_X_pow]
    omega
  refine ⟨B,?_,?_,fun S => ⟨?_,?_⟩⟩
  · intro i j
    apply Border.Agree.lower (s := D+1) (le := Nat.succ_le_succ hh)
    exact ⟨X^(i.val*j.val),by simp only [B,pow_add]⟩
  · intro i j
    rw [deg]
    exact Nat.add_le_add_left (Nat.mul_le_mul i.isLt.le j.isLt.le) _
  · intro i j eq
    have e := deg (S i) j
    change B (S i) j = 0 at eq
    rw [eq,natDegree_zero] at e
    omega
  · intro i k j l hik hjl
    simp only [deg]
    have row : (S i).val < (S k).val := S.strictMono hik
    have col : j.val < l.val := hjl
    have t := Nat.mul_lt_mul_of_pos_left col (Nat.sub_pos_of_lt row)
    rw [Nat.sub_mul,Nat.sub_mul] at t
    have := Nat.mul_le_mul_right j.val row.le
    have := Nat.mul_le_mul_right l.val row.le
    omega

noncomputable def reduce (A : Fin (n+1) → Fin (n+1) → K[X]) (i j : Fin n) :=
  A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ

theorem Pivots.reduce {A : Fin (n+1) → Fin (n+1) → K[X]} (h : Pivots A) :
    Pivots (SectionThree.reduce A) := by
  have deg (i j : Fin n) : (SectionThree.reduce A i j).natDegree =
      (A 0 0).natDegree + (A i.succ j.succ).natDegree := by
    have lt := h.2 0 i.succ 0 j.succ (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    unfold SectionThree.reduce
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_mul (h.1 _ _) (h.1 _ _)]
    rw [natDegree_mul (h.1 _ _) (h.1 _ _),natDegree_mul (h.1 _ _) (h.1 _ _),Nat.add_comm]
    exact lt
  constructor
  · intro i j eq
    have lt := h.2 0 i.succ 0 j.succ (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have e := deg i j
    rw [eq,natDegree_zero] at e
    omega
  · intro i k j l hi hj
    have := h.2 i.succ k.succ j.succ l.succ (Fin.succ_lt_succ_iff.mpr hi)
      (Fin.succ_lt_succ_iff.mpr hj)
    simp only [deg]
    omega

private theorem reduce_bound {A : Fin (n+1) → Fin (n+1) → K[X]}
    (b : ∀ i j, (A i j).natDegree ≤ D) (i j : Fin n) :
    (reduce A i j).natDegree ≤ D+D :=
  diff_bound (mul_bound (b _ _) (b _ _)) (mul_bound (b _ _) (b _ _))

/-- Fraction-free triangular factorization. -/
theorem Pivots.triangular {A : Fin n → Fin n → K[X]} (h : Pivots A)
    (b : ∀ i j, (A i j).natDegree ≤ D) :
    ∃ (q : K[X]) (L U : Fin n → Fin n → K[X]), q ≠ 0 ∧
      q.natDegree ≤ height n D ∧
      (∀ i j, (L i j).natDegree ≤ height n D) ∧ (∀ i j, (U i j).natDegree ≤ height n D) ∧
      (∀ i j, i < j → L i j = 0) ∧ (∀ i j, j < i → U i j = 0) ∧
      ∀ i j, q * A i j = ∑ k, L i k * U k j := by
  induction n generalizing D with
  | zero => exact ⟨1,A,A,one_ne_zero,by simp,fun i => i.elim0,fun i => i.elim0,
      fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨q,L,U,hq,dq,dL,dU,lo,up,eq⟩ := ih h.reduce (reduce_bound b)
    let L' (i j : Fin (n+1)) : K[X] := Fin.cases (A i 0) (fun t => Fin.cases 0 (fun s => L s t) i) j
    let U' (i j : Fin (n+1)) : K[X] := Fin.cases (q*A 0 j) (fun t => Fin.cases 0 (U t) j) i
    refine ⟨q*A 0 0,L',U',mul_ne_zero hq (h.1 _ _),mul_bound dq (b _ _),?_,?_,?_,?_,?_⟩
    · intro i j
      cases j using Fin.cases with
      | zero => exact (b i 0).trans (Nat.le_add_left ..)
      | succ j =>
        cases i using Fin.cases with
        | zero => simp [L']
        | succ i => exact (dL i j).trans (Nat.le_add_right ..)
    · intro i j
      cases i using Fin.cases with
      | zero => exact mul_bound dq (b _ _)
      | succ i =>
        cases j using Fin.cases with
        | zero => simp [U']
        | succ j => exact (dU i j).trans (Nat.le_add_right ..)
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [L',Fin.succ_lt_succ_iff]
      exact lo _ _
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [U',Fin.succ_lt_succ_iff]
      exact up _ _
    · intro i j
      rw [Fin.sum_univ_succ]
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [L',U',Fin.cases_zero,Fin.cases_succ,zero_mul,mul_zero,
          Finset.sum_const_zero,add_zero,← eq,SectionThree.reduce] <;> ring

/-- Solve a row against this basis, with one common polynomial
denominator independent of the right-hand side. -/
theorem Pivots.span {A : Fin n → Fin n → K[X]} (h : Pivots A)
    (b : ∀ i j, (A i j).natDegree ≤ D) :
    ∃ q : K[X], q ≠ 0 ∧ q.natDegree ≤ height n D ∧
      ∀ x : Fin n → K[X], (∀ i, (x i).natDegree ≤ D) → ∃ c : Fin n → K[X],
        (∀ i, (c i).natDegree ≤ height n D) ∧ ∀ j, q*x j = ∑ i, c i * A i j := by
  induction n generalizing D with
  | zero => exact ⟨1,one_ne_zero,by simp,fun x _ => ⟨x,fun i => i.elim0,fun i => i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨q,hq,dq,sp⟩ := ih h.reduce (reduce_bound b)
    refine ⟨q*A 0 0,mul_ne_zero hq (h.1 _ _),mul_bound dq (b _ _),fun x dx => ?_⟩
    obtain ⟨c,dc,hc⟩ := sp (fun j => A 0 0*x j.succ - x 0*A 0 j.succ)
      (fun _ => diff_bound (mul_bound (b _ _) (dx _)) (mul_bound (dx _) (b _ _)))
    let t := q*x 0 - ∑ i, c i * A i.succ 0
    refine ⟨Fin.cases t (fun i => c i*A 0 0), ?_, fun j => ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        exact diff_bound (mul_bound dq (dx _)) (natDegree_sum_le_of_forall_le _ _
          (fun i _ => mul_bound (dc i) (b i.succ 0)))
      | succ i => exact mul_bound (dc i) (b _ _)
    have e : q*(A 0 0*x j - x 0*A 0 j) =
        ∑ i, c i * (A 0 0 * A i.succ j - A i.succ 0 * A 0 j) := by
      cases j using Fin.cases with
      | zero => simp [mul_comm]
      | succ t => exact hc t
    rw [Fin.sum_univ_succ]
    simp only [t,Fin.cases_zero,Fin.cases_succ,sub_mul,Finset.sum_mul,mul_assoc]
    simp only [mul_sub,Finset.sum_sub_distrib] at e
    linear_combination e

/-- Polynomial independence, equivalently independence after clearing
the denominators of a relation over the rational function field. -/
theorem Pivots.independent {A : Fin n → Fin n → K[X]} (h : Pivots A)
    (c : Fin n → K[X]) (zero : ∀ j, ∑ i, c i * A i j = 0) : ∀ i, c i = 0 := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    simp only [Fin.sum_univ_succ] at zero
    have tail : ∀ i : Fin n, c i.succ = 0 := by
      apply ih h.reduce (fun i => c i.succ)
      intro j
      change (∑ i : Fin n, c i.succ * (A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ)) = 0
      have e := congrArg₂ (· - ·)
        (congrArg (A 0 0 * ·) (zero j.succ)) (congrArg (· * A 0 j.succ) (zero 0))
      simp only [mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,mul_zero,zero_mul,
        sub_zero] at e
      simp only [mul_sub,Finset.sum_sub_distrib]
      simp only [mul_assoc,mul_left_comm,mul_comm] at e ⊢
      exact sub_eq_zero.mpr (add_left_cancel (sub_eq_zero.mp e))
    intro i
    cases i using Fin.cases with
    | zero =>
      have e := zero 0
      simp only [tail,zero_mul,Finset.sum_const_zero,add_zero] at e
      exact (mul_eq_zero.mp e).resolve_right (h.1 _ _)
    | succ k => exact tail k

theorem Pivots.coordinates {B : Fin R → Fin m → K[X]} {S : Fin m ↪o Fin R}
    (h : Pivots (fun i => B (S i))) (b : ∀ i j, (B i j).natDegree ≤ D) :
    ∃ (p : K[X]) (C : Fin R → Fin m → K[X]), p ≠ 0 ∧
      p.natDegree ≤ height m D ∧ (∀ i j, (C i j).natDegree ≤ height m D) ∧
      (∀ i j, i ≠ j → C (S i) j = 0) ∧
      ∀ i j, p * B i j = ∑ k, C i k * B (S k) j := by
  classical
  obtain ⟨p,hp,dp,sp⟩ := h.span (fun i => b (S i))
  have each (i : Fin R) : ∃ c : Fin m → K[X],
      (∀ j, (c j).natDegree ≤ height m D) ∧
      (∀ k j, i = S k → k ≠ j → c j = 0) ∧
      ∀ j, p * B i j = ∑ k, c k * B (S k) j := by
    by_cases e : ∃ k, i = S k
    · obtain ⟨k,rfl⟩ := e
      refine ⟨fun j => if k = j then p else 0,?_,?_,?_⟩
      · intro j
        by_cases hj : k = j
        · simpa only [ite_eq_left hj] using dp
        · simp [hj]
      · intro a b eq ne
        exact ite_eq_right (fun t => ne ((S.injective eq).symm.trans t))
      · intro j
        simp [ite_mul]
    obtain ⟨c,dc,eq⟩ := sp (B i) (b i)
    exact ⟨c,dc,fun k _ ne => False.elim (e ⟨k,ne⟩),eq⟩
  choose C dc kept eq using each
  exact ⟨p,C,hp,dp,dc,fun i j => kept (S i) i j rfl,eq⟩

theorem Pivots.factor {B : Fin R → Fin m → K[X]} {S : Fin m ↪o Fin R}
    (h : Pivots (fun i => B (S i))) (b : ∀ i j, (B i j).natDegree ≤ D) :
    ∃ (q : K[X]) (C : Fin R → Fin m → K[X]) (L U : Fin m → Fin m → K[X]), q ≠ 0 ∧
      (∀ i j, i < j → L i j = 0) ∧ (∀ i j, j < i → U i j = 0) ∧
      (∀ i j, i ≠ j → C (S i) j = 0) ∧
      q.natDegree ≤ height m D + height m D ∧
      (∀ i j, (C i j).natDegree ≤ height m D) ∧
      (∀ i j, (L i j).natDegree ≤ height m D) ∧
      (∀ i j, (U i j).natDegree ≤ height m D) ∧
      ∀ i j, q * B i j = ∑ k, C i k * (∑ l, L k l * U l j) := by
  obtain ⟨p,C,hp,dp,dc,kept,coord⟩ := h.coordinates b
  obtain ⟨q,L,U,hq,dq,dl,du,lo,up,step⟩ := h.triangular (fun i => b (S i))
  refine ⟨q*p,C,L,U,mul_ne_zero hq hp,lo,up,kept,mul_bound dq dp,dc,dl,du,fun i j => ?_⟩
  rw [mul_assoc,coord,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← step,mul_left_comm]

/-- Every choice of basis has the same multiplier, normalized to have
first nonzero coefficient one. On a selected row the first expansion
has just the corresponding column available. -/
theorem bounded_bases (A : Fin R → Fin m → K[X]) {h : ℕ} (hh : h ≤ D)
    (hA : ∀ i j, (A i j).natDegree ≤ D) :
    ∃ (B : Fin R → Fin m → K[X]) (a : ℕ) (Q : K[X]),
      Border.Lead a Q 1 ∧ (∀ i j, Border.Agree (h+1) (B i j) (A i j)) ∧
      a+h ≤ basisBound R m D ∧ Q.natDegree ≤ basisBound R m D ∧
      (∀ i j, (Q * B i j).natDegree ≤ basisBound R m D) ∧
      ∀ S : Fin m ↪o Fin R, ∃ (C : Fin R → Fin m → K[X]) (L U : Fin m → Fin m → K[X]),
        (∀ i j, i < j → L i j = 0) ∧ (∀ i j, j < i → U i j = 0) ∧
        (∀ i j, i ≠ j → C (S i) j = 0) ∧
        (∀ i j, (C i j).natDegree ≤ basisBound R m D) ∧
        (∀ i j, (L i j).natDegree ≤ basisBound R m D) ∧
        (∀ i j, (U i j).natDegree ≤ basisBound R m D) ∧
        ∀ i j, Q * B i j = ∑ k, C i k * (∑ l, L k l * U l j) := by
  classical
  obtain ⟨B,agree,db,piv⟩ := perturb A hh hA
  choose q C L U nz lo up kept dq dc dl du eq using fun S => (piv S).factor db
  let g := height m (width R m D)
  let t := Fintype.card (Fin m ↪o Fin R) * (g+g)
  have bound (s : Finset (Fin m ↪o Fin R)) : (∏ S ∈ s, q S).natDegree ≤ t := by
    refine (natDegree_prod_le _ _).trans ?_
    apply le_trans (Finset.sum_le_sum (s:=s) (fun S _ => dq S))
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ s.card_le_univ
  have scale (s : Finset (Fin m ↪o Fin R)) (y : K) :
      (Polynomial.C y * ∏ S ∈ s, q S).natDegree ≤ t := by
    simpa only [Nat.zero_add] using mul_bound (natDegree_C y).le (bound s)
  have total : basisBound R m D = t + g + width R m D := rfl
  let p := ∏ S, q S
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun S _ => nz S)
  obtain ⟨a,b,hb,lead⟩ := Border.first_term _ hp
  have da : a ≤ t := le_trans (le_natDegree_of_ne_zero (show p.coeff a ≠ 0 by
    rw [lead.coeff _ le_rfl,ite_eq_left rfl]
    exact hb)) (bound Finset.univ)
  have dQ : (Polynomial.C b⁻¹ * p).natDegree ≤ t := scale _ _
  refine ⟨B,a,Polynomial.C b⁻¹ * p,?_,agree,?_,?_,?_,fun S => ?_⟩
  · simpa [hb] using (Border.Lead.exact b⁻¹).mul lead
  · rw [total]
    exact Nat.add_le_add (da.trans (Nat.le_add_right ..)) (by unfold width;omega)
  · rw [total]
    omega
  · intro i j
    rw [total]
    exact mul_bound (dQ.trans (Nat.le_add_right ..)) (db i j)
  let w := Polynomial.C b⁻¹ * ∏ T ∈ Finset.univ.erase S, q T
  have mul : Polynomial.C b⁻¹ * p = w * q S := by
    unfold w
    rw [mul_assoc,Finset.prod_erase_mul _ q (Finset.mem_univ S)]
  refine ⟨fun i j => w*C S i j,L S,U S,lo S,up S,?_,?_,?_,?_,fun i j => ?_⟩
  · intro i j ne
    simp only [kept S i j ne,mul_zero]
  · intro i j
    rw [total]
    exact (mul_bound (scale _ _) (dc S i j)).trans (Nat.le_add_right ..)
  · intro i j
    rw [total]
    exact (dl S i j).trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  · intro i j
    rw [total]
    exact (du S i j).trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  · rw [mul,mul_assoc,eq,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm

end ThinMatmul.SectionThree
