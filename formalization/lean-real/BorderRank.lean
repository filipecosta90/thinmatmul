import BorderDirectSum
import Mathlib.Data.Fintype.EquivFin

/-! The source of a border-rank formula is a diagonal tensor.
Rows of its maps are exactly the three polynomial factors per term. -/
set_option autoImplicit false
noncomputable section
namespace ThinMatmul.Border
open Polynomial
universe u
variable {K : Type u} [Field K] {A B : Tensor K} {m n : ℕ}

@[reducible] def diag (K : Type u) [Field K] (n : ℕ) : Tensor K where
  L := Fin n
  M := Fin n
  R := Fin n
  val i j k := if i = j ∧ j = k then 1 else 0

def Ranked (n : ℕ) (A : Tensor K) := Deg (diag K n) A

theorem diag_form (n : ℕ) (f g h : Fin n → K[X]) :
    (diag K n).form f g h = ∑ i, f i * g i * h i := by
  unfold Tensor.form diag
  dsimp only
  simp [ite_and,apply_ite,ite_mul]

theorem Ranked.iff : Ranked n A ↔
    ∃ (f : A.L → Fin n → K[X]) (g : A.M → Fin n → K[X]) (h : A.R → Fin n → K[X])
      (r : ℕ), ∀ x y z, Lead r (∑ i, f x i * g y i * h z i) (A.val x y z) := by
  constructor
  · rintro ⟨f,r,hf⟩
    refine ⟨f.x,f.y,f.z,r,fun x y z => ?_⟩
    rw [← diag_form]
    exact hf x y z
  · rintro ⟨f,g,h,r,ok⟩
    refine ⟨⟨f,g,h⟩,r,?_⟩
    intro x y z
    dsimp only
    erw [diag_form]
    exact ok x y z

theorem Ranked.transfer (f : Ranked n A) (h : Deg A B) : Ranked n B :=
  Deg.trans f h

theorem Ranked.mono (f : Ranked m A) (h : m ≤ n) : Ranked n A := by
  refine Deg.trans (B:=diag K m) ?_ f
  refine Deg.select (Fin.castLE h) (Fin.castLE h) (Fin.castLE h) ?_
  intro i j k
  simp [Fin.ext_iff]

theorem diag_prod (K : Type u) [Field K] (n m : ℕ) :
    Ranked (n*m) ((diag K n).prod (diag K m)) := by
  let e : Fin n × Fin m ≃ Fin (n*m) := Fintype.equivFinOfCardEq (by simp)
  refine Deg.select e e e ?_
  rintro ⟨x,a⟩ ⟨y,b⟩ ⟨z,c⟩
  simp only [Tensor.prod,diag,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  split_ifs <;> simp <;> grind

theorem diag_sum (K : Type u) [Field K] (n m : ℕ) :
    Ranked (n+m) ((diag K n).sum (diag K m)) := by
  let e : Fin n ⊕ Fin m ≃ Fin (n+m) := Fintype.equivFinOfCardEq (by simp)
  refine Deg.select e e e ?_
  rintro (x|a) (y|b) (z|c) <;> simp [Tensor.sum,diag]

theorem Ranked.prod (f : Ranked m A) (g : Ranked n B) : Ranked (m*n) (A.prod B) :=
  (diag_prod K m n).transfer (Deg.prod f g)

theorem Ranked.sum (f : Ranked m A) (g : Ranked n B) : Ranked (m+n) (A.sum B) :=
  (diag_sum K m n).transfer (Deg.sum f g)

theorem diag_cycle (K : Type u) [Field K] (n : ℕ) : Ranked n (diag K n).cycle := by
  refine Deg.select id id id ?_
  intro x y z
  dsimp only [diag, Tensor.cycle, id]
  split_ifs <;> grind

theorem diag_mirror (K : Type u) [Field K] (n : ℕ) : Ranked n (diag K n).mirror := by
  refine Deg.select id id id ?_
  intro x y z
  dsimp only [diag, Tensor.mirror, id]
  split_ifs <;> grind

theorem Ranked.cycle (f : Ranked n A) : Ranked n A.cycle :=
  (diag_cycle K n).transfer (Deg.cycle f)

theorem Ranked.mirror (f : Ranked n A) : Ranked n A.mirror :=
  (diag_mirror K n).transfer (Deg.mirror f)
end ThinMatmul.Border
