import StraightItinerary
import StraightRoots
import BudgetTransfer

/-! The costs of the integer projections and Bézout combination
are polynomial in a single allowance per level. -/
namespace ThinMatmul.Aspect.Scale
open SmoothOrders ShortListScale Population IntegralPlain
open BudgetTransfer (choice_count phi_bounds)
noncomputable section
variable {n d C I x y k U V R S : ℕ}

theorem room_cost (hn : 513 ≤ n) (hd : Φ n ≤ d) :
    let S := 2^(3000*d)
    2^20 ≤ S ∧ (choices n).card ≤ S ∧ dim n ≤ S ∧ n^29 ≤ S ∧ ell n ≤ S ∧ commonBits n ≤ S := by
  intro S
  obtain ⟨pos,el,cb⟩ := phi_bounds hn
  have le : 2^(29*Φ n) ≤ S := Nat.pow_le_pow_right (by decide) (by omega)
  have h : (choices n).card ≤ 2^(29*Φ n) := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast,Nat.cast_mul,Nat.cast_ofNat]
    exact choice_count hn
  have db : dim n ≤ S := Nat.pow_le_pow_right (by decide) (by omega)
  have b : n^29 ≤ S := by
    apply (Nat.pow_le_pow_left (ell_lower n) 29).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have es : ell n ≤ S := (Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨Nat.pow_le_pow_right (by decide) (by omega),h.trans le,db,b,es,
    (Nat.lt_two_pow_self).le.trans db⟩

theorem polynomial_cost (h : 2^20 ≤ S) :
    let L := (2*(S+S)+2) * (S*(R*S^5*(10*S^2))+(S+1)*R)
    let Z := (2*(28*S+2*(S*S))+2) * (S*((R*S^5+R+R)*(20*S^3))+S*(4*R))
    L+L+S*(R*(S*S))+Z ≤ R*S^20 := by
  intro L Z
  have p : 0 < S := by omega
  have u (a : ℕ) (ha : a ≤ 19) : S^a*R ≤ S^19*R :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p ha)
  have v := Nat.mul_le_mul_left (S^19*R) h
  unfold L Z
  rw [show R*S^20 = S^19*R*S by ring]
  linarith only [v,u 0 (by decide),u 1 (by decide),u 2 (by decide),u 3 (by decide),
    u 4 (by decide),u 5 (by decide),u 6 (by decide),u 7 (by decide),u 8 (by decide),
    u 9 (by decide),u 10 (by decide),u 11 (by decide),Nat.zero_le (S^19*R)]

abbrev resources (C n d : ℕ) := seed C n d * (2^(C*d))^3 * (capacity n)^(2*d)

abbrev expense (d : ℕ) := 2^(3000*d)

theorem resources_bound (n d C : ℕ) :
    ((resources C n d * (2^(3000*d))^20:ℕ):ℝ) ≤
      (2:ℝ)^(2*n*(d:ℝ)+outer C n d+(3*(C:ℝ)+100000)*d) := by
  have cap : capacity n ≤ 2^(n+2) := by
    unfold capacity reservation
    have h : 2^(n+1)/n^20 ≤ 2^(n+1) := Nat.div_le_self ..
    rw [pow_succ _ (n+1)]
    omega
  apply (Nat.cast_le (α:=ℝ)).mpr (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left cap (2*d)))) |>.trans
  unfold seed
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,Nat.cast_pow,Nat.cast_ofNat,
    ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold outer scale BlockVariance.sigma
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) d]

end
end ThinMatmul.Aspect.Scale
