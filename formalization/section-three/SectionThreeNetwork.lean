import SectionThreePorts

/-! The complete right and decoder networks fit the same degree-three
polynomial bound as the count of scalar operations. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
namespace ThinMatmul.SectionThree.Expansion
open Transpose Finset
open FiniteFormula (Grid grid)
noncomputable section
open scoped Classical

variable {K : Type} [Field K] {b k d R H g q u v : ℕ} {p : Powered K b k R H}
variable (E : Expansion p d g q)

def portOverhead (R H : ℕ) := 64*(R+1)*(H+1)^3

theorem port_charge (hb : 0 < b) (hn : b*k ≤ R) :
    E.portCost + (E.portCost + E.terms) + b^d*k^d + E.terms ≤
      portOverhead R H * (d+1)^3 * total R (b^2) d g q := by
  let T := total R (b^2) d g q
  let s := (H+1)*(d+1)
  let U := T*s^3*(R+1)
  have base : R^d ≤ T :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (b^2)^g)).trans
      (Nat.le_mul_of_pos_right _ (by unfold widthBound; positivity))
  have count : E.size ≤ T := by
    unfold size T total
    rw [mul_assoc]
    have cap := sum_le_sum (s := univ) (fun w _ => E.count w)
    simpa only [sum_const,smul_eq_mul,card_univ,Word,Fintype.card_fun,Fintype.card_fin] using cap
  have lower : p.h*d+1 ≤ s := by
    have := Nat.mul_le_mul_right d p.target
    unfold s
    rw [Nat.succ_mul,Nat.mul_succ]
    omega
  have pos : 0 < s := by omega
  have major (j : ℕ) (h : j ≤ 3) : T*s^j ≤ U :=
    (Nat.mul_le_mul_left T (Nat.pow_le_pow_right pos h)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos R))
  have ins : (b*k)^d ≤ U :=
    ((Nat.pow_le_pow_left hn _).trans base).trans (by simpa using major 0 (by decide))
  have ts : E.terms ≤ T*s^2 :=
    Nat.mul_le_mul count ((triple_bound _).trans (Nat.pow_le_pow_left lower _))
  have wires : E.terms ≤ U := ts.trans (major 2 (by decide))
  have slots := Nat.mul_le_mul base lower
  have bank : R^d*(p.h*d+1) ≤ U := slots.trans (by simpa using major 1 (by decide))
  have taps : E.terms*(3*(p.h*d+2)) ≤ U*6 := by
    refine (Nat.mul_le_mul ts (show 3*(p.h*d+2) ≤ s*6 by omega)).trans ?_
    rw [show T*s^2*(s*6) = T*s^3*6 by ring]
    exact Nat.mul_le_mul_right 6 (major 3 (by decide))
  have z : b*k*(H+1)+1 ≤ (R+1)*(H+1) := by
    have := Nat.mul_le_mul_right (H+1) hn
    rw [Nat.succ_mul]
    omega
  have layers : (b*k*(H+1)+1)*d ≤ (R+1)*s := by
    unfold s
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul z (Nat.le_succ d)
  have dense : R^d*(p.h*d+1)*((b*k*(H+1)+1)*d) ≤ U := by
    refine (Nat.mul_le_mul slots layers).trans ?_
    rw [show T*s*((R+1)*s) = T*s^2*(R+1) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide)))
  have port : E.portCost ≤ 18*U := by
    unfold portCost SectionThree.Wire.attachCost
    dsimp only
    rw [show R^d*(p.h*d+1)*(1+3*(b*k*(H+1)+1)*d) =
      R^d*(p.h*d+1)+3*(R^d*(p.h*d+1)*((b*k*(H+1)+1)*d)) by ring]
    omega
  rw [← mul_pow,show portOverhead R H * (d+1)^3 * total R (b^2) d g q = 64*U by
    unfold portOverhead U T s
    ring]
  omega

theorem networks (hn : b*k ≤ R) (pos : 0 < b*k)
    (J : Network K (Grid u v × Grid (b^d) (b^d)) (Grid u v × Address b R d g q H))
    (ok : ∀ x i z, J.eval x (i,z) =
      ScanCircuit.dot (grid _ _).entries E.plan.first z (fun t => x (i,t))) :
    ∃ N : E.plan.Networks u v, N.first = J ∧
      N.right.cost + N.decode.cost + b^d*k^d + E.terms ≤
        portOverhead R H * (d+1)^3 * total R (b^2) d g q := by
  obtain ⟨Y,cy,ey⟩ := E.right_network hn pos
  obtain ⟨Z,cz,ez⟩ := E.decode_network hn pos
  refine ⟨⟨J,Y,Z,ok,ey,ez⟩,rfl,?_⟩
  exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add cy cz) _) _).trans
    (E.port_charge (Nat.pos_of_mul_pos_right pos) hn)

end
end ThinMatmul.SectionThree.Expansion
