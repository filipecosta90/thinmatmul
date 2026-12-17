import ThinMatmul.BlockVarianceShear

/-!
# Size of the reserve before and during a shear

A spare value is added only to the digits assigned to active
factors. The others keep all h of their original positions.
-/
namespace ThinMatmul.BlockVariance
open Lean.Grind Std
open ThinMatmul.SpareCopies (Factor)
variable {n k h d j σ D : Nat}

def height (k : Nat) := 2^(12*k)

theorem reserve (K d σ k : Nat) (enough : 6 ≤ K) :
    2^((2*K-12)*d*σ*k) * (height k)^(d*σ) = 2^(2*K*d*σ*k) := by
  rw [height,← Nat.pow_mul,← Nat.pow_add]
  congr 1
  rw [show 12*k*(d*σ) = 12*d*σ*k by ac_rfl,← Nat.add_mul,← Nat.add_mul,← Nat.add_mul]
  rw [Nat.sub_add_cancel (by omega : 12 ≤ 2*K)]

theorem one_spare (room : j ≤ h) : (h-j)*(h+1)^j ≤ h*h^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : (h-(j+1))*(h+1) ≤ (h-j)*h := by
      rw [Nat.mul_succ,show h-j = (h-(j+1))+1 by omega,Nat.succ_mul]
      omega
    rw [Nat.pow_succ',Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ e)
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (ih (by omega))

theorem ratio (u : Nat) (hu : 2 ≤ u) (hj : j ≤ u) (large : u*u ≤ h) :
    u*(h+1)^j ≤ (u+2)*h^j := by
  have hh : u ≤ h := Nat.le_trans (Nat.le_mul_of_pos_left u (by omega : 0 < u)) large
  have room : (u+2)*j ≤ 2*h := by
    have z := Nat.mul_le_mul (show u+2 ≤ 2*u by omega) hj
    rw [Nat.mul_assoc] at z
    omega
  have pay : u*h ≤ (u+2)*(h-j) := by
    rw [Nat.mul_sub,Nat.add_mul]
    omega
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < h)
  rw [Nat.mul_right_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _ pay)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_comm (h^j)]
  exact one_spare (by omega)

theorem padded_copies (hn : 2 ≤ n) (log : n ≤ 2^k)
    (size : D ≤ n^6) (active : j ≤ D) :
    n^6 * ((height k+1)^j * (height k)^(D-j)) ≤ (n^6+2)*(height k)^D := by
  have lo : 2 ≤ n^6 := Nat.le_trans hn (Nat.le_self_pow (by decide) n)
  have hi : (n^6)*(n^6) ≤ height k := by
    rw [← Nat.pow_add,height,Nat.mul_comm 12,Nat.pow_mul]
    exact Nat.pow_le_pow_left log _
  have z := ratio _ lo (Nat.le_trans active size) hi
  rw [← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ z)
  rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le active]
  exact Nat.le_refl _

universe u v
variable {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
  [OrderedRing A] {K : Type u} [CommRing K] {P : Nat}

omit [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] in
theorem slot_bound (hn : 2 ≤ n) (log : n ≤ 2^k) (hd : d ≤ n^5) (hs : σ ≤ n)
    (bias : Layer.Bias A) (p : Nat) (r : K) (dir : Bool) (f : List (Factor K))
    (fit : Layer.Support f P) (active : f.length ≤ d*σ) (moves : List Move) :
    n^6 * (positions bias (height k) p r dir f fit moves (d*σ)).size ≤
      (n^6+2)*((tuples moves).size * (f.map (fun a => a.rows.size)).prod * (height k)^(d*σ)) := by
  have z := padded_copies hn log (Nat.le_trans (Nat.mul_le_mul hd hs)
    (Nat.le_of_eq (Nat.pow_succ n 5).symm)) active
  rw [positions_size]
  apply Nat.le_trans _ (Nat.le_trans
    (Nat.mul_le_mul_left ((tuples moves).size * (f.map (fun a => a.rows.size)).prod) z)
    (Nat.le_of_eq (by ac_rfl)))
  exact Nat.le_of_eq (by ac_rfl)

end ThinMatmul.BlockVariance
