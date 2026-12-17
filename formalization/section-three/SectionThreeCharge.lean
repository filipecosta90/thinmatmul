import SectionThreeSupport
import SectionThreeCost

/-! The same expansion gives both the short bilinear formula and
the input and output evaluation by dense digit transforms. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ThinMatmul.SectionThree
open Polynomial Finset SharedScan
noncomputable section
variable {K : Type} [Field K] {b k d m R H g q : ℕ} {p : Powered K b k R H}

theorem Expansion.output (E : Expansion p d g q)
    (x : Word d (b^2) → K) (y : Word d (b*k) → K) (i : Word d b) (l : Word d k) :
    (∑ j : Word d b, x (pairWords (squareIndex b) (i,j)) *
      y (pairWords (columnIndex b k) (j,l))) =
    (evaluate (fun _ : Fin d => p.Z) (pairWords (columnIndex b k) (i,l))
      (fun w => accumulated (p.h*d) (E.support w)
        (fun e => E.bank.read g e (fun z => C (x z))) (E.path w)
        (evaluate (fun _ => p.Y) w (fun v => C (y v))))).coeff (p.h*d) :=
  p.output E.support _ E.path x y i l (fun w => E.expand w _)

def Expansion.size (E : Expansion p d g q) := ∑ w, (E.support w).card
def Expansion.terms (E : Expansion p d g q) := E.size * triples (p.h*d)
def Expansion.work (E : Expansion p d g q) := vectorWork d (b*k) R H (p.h*d) E.size
def total (R m d g q : ℕ) := R^d*m^g*(widthBound d m g q)^2
def overhead (R H : ℕ) := 8*(R+1)*(H+1)^3

theorem Expansion.charge (E : Expansion p d g q) (hb : 0 < b) (hn : b*k ≤ R) :
    max E.terms E.work ≤ overhead R H * (d+1)^3 * total R (b^2) d g q := by
  have le : E.size ≤ total R (b^2) d g q := by
    unfold size total
    rw [mul_assoc]
    have cap := sum_le_sum (s := univ) (fun w _ => E.count w)
    simpa only [sum_const,smul_eq_mul,card_univ,Word,Fintype.card_fun,Fintype.card_fin] using cap
  have base : R^d ≤ total R (b^2) d g q :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (b^2)^g)).trans
      (Nat.le_mul_of_pos_right _ (by unfold widthBound; positivity))
  obtain ⟨terms,work⟩ := p.cost hn E.support
  rw [mul_comm _ (total ..)]
  apply max_le
  · refine terms.trans (Nat.mul_le_mul le ?_)
    have z : H*d+1 ≤ (H+1)*(d+1) := by rw [Nat.succ_mul,Nat.mul_succ]; omega
    refine (Nat.pow_le_pow_left z 2).trans ?_
    rw [mul_pow, overhead]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)).trans
        (Nat.le_mul_of_pos_left _ (by positivity)))
      (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
  · refine work.trans ((Nat.mul_le_mul_right _ (Nat.add_le_add base le)).trans ?_)
    unfold overhead
    exact le_of_eq (by ring)

end
end ThinMatmul.SectionThree
