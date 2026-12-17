import RamDesign
import FullTransfer
/-! For a fixed positive gap we may use a single sufficiently large
integer scale with zero tilt. It is independent of the query dimensions.
The rounded roots need only have a sufficiently long first side. -/
namespace ThinMatmul.WordRAM
open Straight
variable {a b c m d e f g h t D : ℕ}

structure Offer (a b c : ℕ) where
  columns : ℕ
  script : Script a c columns 3
  enough : b ≤ columns

namespace Offer

def middle (u : Offer a b c) : Design a b c :=
  .middle u.script le_rfl u.enough le_rfl

def last (u : Offer a b c) : Design a c b :=
  .last u.script le_rfl u.enough le_rfl

def Good (u : Offer a b c) (m : ℕ) :=
  b ≤ a ∧ b ≤ c ∧ u.script.emit.P.work ≤ m*(a*c)

theorem budgets (u : Offer a b c) (good : u.Good m) (wide : 1+2*m ≤ D) :
    u.middle.Fits (D*(a*c)) ∧ u.last.Fits (D*(a*c)) := by
  obtain ⟨x,y,z⟩ := good
  have xy := Nat.mul_le_mul_left a y
  have yz := Nat.mul_le_mul_right c x
  have bd := Nat.mul_le_mul_right (a*c) wide
  rw [add_mul,one_mul,mul_assoc 2 m] at bd
  rw [middle,last,Design.Fits,Design.Fits,Design.middle_cost,Design.last_cost]
  simp only [area,max_le_iff,mul_comm c b]
  omega

end Offer

noncomputable section
open Real Cascade BudgetTransfer ShortListScale

variable {δ ε ρ x y : ℝ}

/-- Positive logarithmic gap with a prescribed thin inner length.
All analytic parameters are erased once the script is supplied. -/
def Covers (δ ε : ℝ) (m : ℕ) (Y : ℝ) :=
  ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ∀ (ρ x : ℝ),
    δ ≤ ρ → ρ ≤ 1-δ → 0 ≤ x → Y ≤ x →
    2*(1-ρ)*x = lg a → 2*ρ*x = lg c → lg b ≤ (κ ρ-ε)*x →
    ∃ u : Offer a b c, u.Good m

theorem covers (hd : 0 < δ) (hs : δ ≤ 1/2) (he : 0 < ε) :
    ∃ m Y, Covers δ ε m Y := by
  obtain ⟨A,D,ha,_,N,build⟩ := three_step_script hd hs le_rfl
  obtain ⟨n₀,h₀⟩ := exists_nat_ge (A/ε)
  let n := max (N+1) n₀
  have hn : 0 < n := by unfold n;omega
  have ample : A ≤ ε*n := by
    rw [mul_comm]
    exact (div_le_iff₀ he).mp (h₀.trans (Nat.cast_le.mpr (le_max_right ..)))
  let H := factor A (Φ n)
  let m := ⌈H⌉₊
  refine ⟨m,3*(n:ℝ)*Φ n,?_⟩
  intro a b c ap bp cp ρ x lo hi xp huge ea ec fit
  obtain ⟨_,_,upper,all⟩ := build n (by unfold n;omega) ρ x lo hi huge
  obtain ⟨w,wp,plan,bill,wide⟩ := all 0 (by simp)
  let q := SharpBoundary.quotient (184921:ℕ) D n x
  have margin : A*q ≤ ε*x := by
    have eq := mul_le_mul_of_nonneg_left upper (zero_le_one.trans ha)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < n)] at eq
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<n)
    unfold q
    linarith only [eq,mul_le_mul_of_nonneg_right ample xp]
  have le : lg b ≤ κ ρ*x := fit.trans (mul_le_mul_of_nonneg_right (by linarith) xp)
  have ba := (lg_le bp ap).mp (by
    rw [← ea]
    exact le.trans (mul_le_mul_of_nonneg_right (by unfold κ; nlinarith [sq_nonneg (1-ρ)]) xp))
  have bc := (lg_le bp cp).mp (by
    rw [← ec]
    exact le.trans (mul_le_mul_of_nonneg_right (by unfold κ; nlinarith [sq_nonneg ρ]) xp))
  have bw : b ≤ w := by
    apply (lg_le bp wp).mp
    simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero] at wide
    unfold lg
    unfold lg at fit
    unfold q at margin
    linarith only [wide,margin,fit]
  have row : side (2*(1-ρ)) x = a := by rw [side,ea,recover ap,Nat.ceil_natCast]
  have col : side (2*ρ) x = c := by rw [side,ec,recover cp,Nat.ceil_natCast]
  subst a c
  refine ⟨⟨w,plan,bw⟩,ba,bc,?_⟩
  have size : vol x ≤ (side (2*(1-ρ)) x:ℝ)*side (2*ρ) x := by
    rw [vol,show 2*x=2*(1-ρ)*x+2*ρ*x by ring,rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
  rw [wide_zero] at bill
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_mul,mul_comm (m:ℝ)]
  exact bill.work.trans (mul_le_mul size (Nat.le_ceil _) (by unfold factor;positivity)
    (by positivity))

end
end ThinMatmul.WordRAM
