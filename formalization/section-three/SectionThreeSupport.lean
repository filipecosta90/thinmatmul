import SectionThreeBranch

/-! A common set of first forms for every word in a tensor power. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ThinMatmul.SectionThree
open Polynomial Finset SharedScan
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {b k d m R H g q : ℕ} {ε : ℝ}

abbrev Label (R d m : ℕ) := (Fin m ↪o Fin R) × Key d m

structure Factors (K : Type) [Field K] (R m H : ℕ) where
  L : (Fin m ↪o Fin R) → Fin m → Fin m → K[X]
  U : (Fin m ↪o Fin R) → Fin m → Fin m → K[X]
  dl : ∀ S i j, (L S i j).natDegree ≤ H
  du : ∀ S i j, (U S i j).natDegree ≤ H

def Factors.read (A : Factors K R m H) (g : ℕ) (e : Label R d m) :=
  saved (A.L e.1) (A.U e.1) d g e.2

/-- The set of rows used by one word and their polynomial multipliers. -/
structure Expansion (p : Powered K b k R H) (d g q : ℕ) where
  bank : Factors K R (b^2) H
  support : Word d R → Finset (Label R d (b^2))
  path : Word d R → Label R d (b^2) → K[X]
  count : ∀ w, (support w).card ≤ (b^2)^g * (widthBound d (b^2) g q)^2
  allowed : ∀ w, ∀ e ∈ support w, Allowed g q e.2
  expand : ∀ w x, powerRow p.P w x = ∑ e ∈ support w, path w e * bank.read g e x

theorem Powered.expand (p : Powered K b k R H) (hb : 0 < b)
    (enough : b^2 ≤ R) (small : (R:ℝ) ≤ (1+ε)*(b^2:ℕ))
    (fit : d ≤ q*⌊ε*d⌋₊) : Nonempty (Expansion p d ⌊ε*d⌋₊ q) := by
  choose C L U lo up kept _dc dl du fac using p.factors
  let A : Factors K R (b^2) H := ⟨L,U,dl,du⟩
  let g := ⌊ε*d⌋₊
  have all (w : Word d R) :
      ∃ T : Finset (Label R d (b^2)), T.card ≤ (b^2)^g * (widthBound d (b^2) g q)^2 ∧
      (∀ e ∈ T, Allowed g q e.2) ∧ Represents (A.read g) T (powerRow p.P w) := by
    obtain ⟨S,E,loc,h⟩ := rare_positions (by positivity) w enough small
    obtain ⟨T,c,ok,rep⟩ := expand_row (by positivity) fit w S E (Nat.le_floor h)
      loc (lo S) (up S) (kept S) (fac S)
    refine ⟨_,card_image_le.trans c,?_,rep.tag (fun a => (S,a)) Prod.snd
      (fun _ => rfl) (fun _ => rfl)⟩
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact ok a ha
  choose s n legal repr using all
  unfold Represents at repr
  choose path eq using repr
  exact ⟨⟨A,s,path,n,legal,eq⟩⟩

variable {p : Powered K b k R H}

theorem Expansion.correct (E : Expansion p d g q)
    (x : Word d (b^2) → K) (y : Word d (b*k) → K) (i : Word d b) (l : Word d k) :
    (∑ j : Word d b, x (pairWords (squareIndex b) (i,j)) *
      y (pairWords (columnIndex b k) (j,l))) =
    ∑ w, ∑ e ∈ E.support w, ∑ s ∈ range (p.h*d+1), ∑ t ∈ range (p.h*d-s+1),
      (E.bank.read g e (fun z => C (x z))).coeff s *
      (E.path w e * evaluate (fun _ => p.Y) w (fun v => C (y v))).coeff t *
      (∏ u, p.Z (columnIndex b k (i u,l u)) (w u)).coeff (p.h*d-s-t) :=
  p.extract E.support _ E.path x y i l (fun w => E.expand w _)

end
end ThinMatmul.SectionThree
