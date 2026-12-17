import BorderCut
import Mathlib.Tactic.Linarith

/-! At a leaf the two reader positions select disjoint pieces of the
same dot. Their common label is compared with the held position by a
single square in the monomial exponents. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ThinMatmul.Border
open Polynomial
universe u
variable {K : Type u} [Field K] {W H L g : ℕ}

@[reducible] def dot (K : Type u) [Field K] (W : ℕ) : Tensor K where
  L := Unit
  M := Fin W
  R := Fin W
  val _ i j := if i = j then 1 else 0

@[reducible] def pieces (K : Type u) [Field K] (H L g : ℕ) : Tensor K where
  L := Fin H
  M := Fin H × Fin L × Fin g
  R := Fin H × Fin L × Fin g
  val x a b := if x = a.1 ∧ a = b then 1 else 0

theorem unpack (K : Type u) [Field K] (H L g : ℕ) :
    Deg (pieces K H L g) ((diag K H).prod (dot K (L*g))) := by
  let e : Fin (L*g) ≃ Fin L × Fin g := (Fintype.equivFinOfCardEq (by simp)).symm
  refine Deg.select Prod.fst (fun i => (i.1,e i.2)) (fun i => (i.1,e i.2)) ?_
  rintro ⟨x,_⟩ ⟨y,i⟩ ⟨z,j⟩
  simp only [Tensor.prod,diag,dot,Prod.mk.injEq,e.apply_eq_iff_eq]
  split_ifs <;> simp <;> grind

def top (H L : ℕ) := 2*H*(H+L)

theorem lastBound (i : Fin H) (z : Fin L) :
    2*i.val*(i.val + z.val) ≤ top H L := by
  exact Nat.mul_le_mul (by omega) (by omega)

theorem agrees (i : Fin H) (z : Fin L) :
    i.val^2 + (i.val^2 + 2*i.val*z.val) + (top H L - 2*i.val*(i.val+z.val)) = top H L := by
  rw [show i.val^2 + (i.val^2 + 2*i.val*z.val) = 2*i.val*(i.val+z.val) by ring]
  exact Nat.add_sub_cancel' (lastBound i z)

theorem disagrees (x i : Fin H) (y z : Fin L)
    (meet : x.val + y.val = i.val + z.val) (ne : x ≠ i) :
    top H L < x.val^2 + (i.val^2 + 2*i.val*y.val) + (top H L - 2*i.val*(i.val+z.val)) := by
  have bound := lastBound i z
  have square : 2*i.val*x.val < x.val^2+i.val^2 := by
    rcases lt_or_gt_of_ne (show x.val ≠ i.val from ne ∘ Fin.ext) with lt|gt
    · nlinarith
    · nlinarith
  have a : 2*i.val*(i.val+z.val) < x.val^2 + (i.val^2+2*i.val*y.val) := by
    rw [← meet]
    nlinarith
  omega

def pack (h : H*g ≤ W) (i : Fin H) (k : Fin g) : Fin W :=
  Fin.castLE h ((Fintype.equivFinOfCardEq (by simp) : Fin H × Fin g ≃ Fin (H*g)) (i,k))

theorem pack_eq (h : H*g ≤ W) (i j : Fin H) (k r : Fin g) :
    pack h i k = pack h j r ↔ i = j ∧ k = r := by
  simp [pack]

def release (K : Type u) [Field K] (L : ℕ) (h : H*g ≤ W) :
    Maps ((dot K W).prod (convolution K H L)) (pieces K H L g) where
  x i := row (pt ()) i (i.val^2)
  y u := row (pt (pack h u.1 u.2.2)) u.2.1 (u.1.val^2 + 2*u.1.val*u.2.1.val)
  z v := row (pt (pack h v.1 v.2.2))
    (⟨v.1.val+v.2.1.val,by omega⟩ : Fin (H+L-1))
    (top H L - 2*v.1.val*(v.1.val+v.2.1.val))

theorem release_valid (K : Type u) [Field K] (L : ℕ) (h : H*g ≤ W) :
    (release K L h).valid (top H L) := by
  rintro x ⟨i,y,k⟩ ⟨j,z,r⟩
  dsimp only [release]
  erw [row_form, Tensor.at_pt]
  simp only [Prod.mk.injEq,pack_eq]
  by_cases eq : i = j ∧ k = r
  · obtain ⟨rfl,rfl⟩ := eq
    simp only [true_and,and_true,ite_true,map_one,mul_one]
    by_cases meet : x.val + y.val = i.val + z.val
    · rw [ite_eq_left meet]
      by_cases same : x = i
      · subst x
        have hy : y = z := Fin.ext (by omega)
        subst z
        rw [agrees]
        simp only [and_self,ite_true]
        unfold Lead
        rw [map_one,mul_one]
        exact Agree.rfl _
      simp only [same,false_and,ite_false]
      simpa only [mul_one] using Lead.higher (disagrees x i y z meet same) (1:K[X])
    · have e : ¬ (x = i ∧ y = z) := by rintro ⟨rfl,rfl⟩;exact meet rfl
      simp only [meet,e,ite_false]
      exact Lead.zero
  · have e : ¬ (x = i ∧ i = j ∧ y = z ∧ k = r) := fun a => eq ⟨a.2.1,a.2.2.2⟩
    simp only [eq,e,ite_false,map_zero,mul_zero,ite_self]
    exact Lead.zero

theorem separate (K : Type u) [Field K] (W H L : ℕ) :
    Deg ((dot K W).prod (convolution K H L))
      ((diag K H).prod (dot K (L*(W/H)))) :=
  Deg.trans ⟨_,_,release_valid K L (Nat.mul_div_le W H)⟩ (unpack K H L _)

end ThinMatmul.Border
