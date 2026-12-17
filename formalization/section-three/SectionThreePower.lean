import SectionThreeFlat

/-! The polynomial short-list construction on an actual multiplication
tensor. The entries of a powered input are indexed by pairs of words. -/
set_option autoImplicit false
namespace ThinMatmul.SectionThree
open Polynomial Border SharedScan
variable {K : Type} [Field K] {b k m n d R D : ℕ}

abbrev Word (d n : ℕ) := Fin d → Fin n

def pairWords {u v : ℕ} (e : Fin u × Fin v ≃ Fin m) : Word d u × Word d v ≃ Word d m where
  toFun p i := e (p.1 i,p.2 i)
  invFun w := (fun i => (e.symm (w i)).1,fun i => (e.symm (w i)).2)
  left_inv p := by simp
  right_inv w := by funext i; simp

def indicator (K : Type) [Field K] (e : Fin b × Fin b ≃ Fin m) (f : Fin b × Fin k ≃ Fin n)
    (i : Fin m) (j l : Fin n) : K :=
  if (e.symm i).1 = (f.symm l).1 ∧ (e.symm i).2 = (f.symm j).1 ∧
     (f.symm j).2 = (f.symm l).2 then 1 else 0

/-- Only triples with matching row, inner and column words survive. -/
theorem product_identity (e : Fin b × Fin b ≃ Fin m) (f : Fin b × Fin k ≃ Fin n)
    (x : Word d m → K) (y : Word d n → K) (i : Word d b) (l : Word d k) :
    (∑ u, ∑ v, (∏ s, indicator K e f (u s) (v s) (f (i s,l s))) * x u * y v) =
      ∑ j : Word d b, x (pairWords e (i,j)) * y (pairWords f (j,l)) := by
  rw [← (pairWords e (d:=d)).sum_comp,Fintype.sum_prod_type]
  simp_rw [← (pairWords f (d:=d)).sum_comp, Fintype.sum_prod_type]
  simp only [pairWords,Equiv.coe_fn_mk,indicator,Equiv.symm_apply_apply,Finset.prod_boole,
    Finset.mem_univ,forall_const,forall_and,← funext_iff,ite_mul,one_mul,zero_mul]
  simp [ite_and]

def squareIndex (b : ℕ) : Fin b × Fin b ≃ Fin (b^2) :=
  finProdFinEquiv.trans (finCongr (pow_two b).symm)

def columnIndex (b k : ℕ) : Fin b × Fin k ≃ Fin (b*k) := finProdFinEquiv

/-- The three arrays are fixed before the power is chosen. H bounds
all factor degrees as well as the target coefficient per digit. -/
structure Powered (K : Type) [Field K] (b k R H : ℕ) where
  P : Fin R → Fin (b^2) → K[X]
  Y : Fin R → Fin (b*k) → K[X]
  Z : Fin (b*k) → Fin R → K[X]
  h : ℕ
  target : h ≤ H
  first : ∀ i j, (P i j).natDegree ≤ H
  right : ∀ i j, (Y i j).natDegree ≤ H
  out : ∀ i j, (Z i j).natDegree ≤ H
  factors : ∀ S : Fin (b^2) ↪o Fin R,
    ∃ (C : Fin R → Fin (b^2) → K[X]) (L U : Fin (b^2) → Fin (b^2) → K[X]),
      (∀ i j, i < j → L i j = 0) ∧ (∀ i j, j < i → U i j = 0) ∧
      (∀ i j, i ≠ j → C (S i) j = 0) ∧
      (∀ i j, (C i j).natDegree ≤ H) ∧ (∀ i j, (L i j).natDegree ≤ H) ∧
      (∀ i j, (U i j).natDegree ≤ H) ∧
      ∀ i j, P i j = ∑ u, C i u * (∑ v, L u v * U v j)
  lead : ∀ {d : ℕ} (x : Word d (b^2) → K) (y : Word d (b*k) → K)
      (i : Word d b) (l : Word d k),
    Lead (h*d)
      (∑ w : Word d R, evaluate (fun _ => P) w (fun u => C (x u)) *
        evaluate (fun _ => Y) w (fun v => C (y v)) *
        (∏ t, Z (columnIndex b k (i t,l t)) (w t)))
      (∑ j : Word d b,
        x (pairWords (squareIndex b) (i,j)) * y (pairWords (columnIndex b k) (j,l)))

/-- Move each path multiplier to the vector factor before taking
coefficients. The support may depend on the word. -/
theorem Powered.extract {H : ℕ} (p : Powered K b k R H)
    {F : Type} (support : Word d R → Finset F) (left : F → K[X]) (path : Word d R → F → K[X])
    (x : Word d (b^2) → K) (y : Word d (b*k) → K) (i : Word d b) (l : Word d k)
    (expand : ∀ w : Word d R, evaluate (fun _ => p.P) w (fun u => C (x u)) =
      ∑ e ∈ support w, path w e * left e) :
    (∑ j : Word d b, x (pairWords (squareIndex b) (i,j)) *
      y (pairWords (columnIndex b k) (j,l))) =
    ∑ w, ∑ e ∈ support w, ∑ s ∈ Finset.range (p.h*d+1), ∑ t ∈ Finset.range (p.h*d-s+1),
      (left e).coeff s *
      (path w e * evaluate (fun _ => p.Y) w (fun v => C (y v))).coeff t *
      (∏ u, p.Z (columnIndex b k (i u,l u)) (w u)).coeff (p.h*d-s-t) :=
  SectionThree.extract support _ left path _ _ expand (p.lead x y i l)

end ThinMatmul.SectionThree
