import ThinMatmul.LayerReserved

/-!
# Rounding the copy alphabet

Choose the alphabet after fixing a pass. Rounding up to a power
and reserving a spare digit together cost at most two extra letters
per digit. Thus only the unpadded dimension of each pass is needed
to check the space bound, up to a factor 1+1/C.
-/
namespace ThinMatmul.Layer
open Lean.Grind
variable {A C d x y t p N P W n : Nat}

theorem root_interval (hd : 0 < d) (lo : x^d ≤ A) :
    ∃ y : Nat, x ≤ y ∧ y^d ≤ A ∧ A ≤ (y+1)^d := by
  suffices ∀ z, A ≤ z^d → ∃ y : Nat, x ≤ y ∧ y^d ≤ A ∧ A ≤ (y+1)^d from
    this A (Nat.le_self_pow (by omega) _)
  intro z
  induction z with
  | zero =>
    intro h
    have le := (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hd)).mp (Nat.le_trans lo h)
    exact ⟨0,le,Nat.le_trans (Nat.pow_le_pow_left (Nat.zero_le _) _) lo,Nat.le_trans h (Nat.pow_le_pow_left (by decide) _)⟩
  | succ z ih =>
    intro h
    by_cases e : A ≤ z^d
    · exact ih e
    by_cases f : (z+1)^d ≤ A
    · exact ⟨z+1,(Nat.pow_le_pow_iff_left (Nat.ne_of_gt hd)).mp (Nat.le_trans lo h),f,
        Nat.le_trans h (Nat.pow_le_pow_left (Nat.le_succ _) _)⟩
    have short : x ≤ z := by
      exact Nat.le_of_not_gt (fun nx => f (Nat.le_trans (Nat.pow_le_pow_left nx _) lo))
    exact ⟨z,short,by omega,h⟩

theorem two_letters (room : d*2 ≤ y) : (y-d*2) * (y+2)^d ≤ y*y^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul] at room ⊢
    have h : (y-(d*2+2))*(y+2) ≤ (y-d*2)*y := by
      rw [Nat.mul_add,show y-d*2 = (y-(d*2+2))+2 by omega,Nat.add_mul]
      omega
    rw [Nat.pow_succ',Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ h)
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (ih (by omega))

theorem round_spare (hd : 0 < d) (room : ((C+1)*(d*2))^d ≤ A) :
    ∃ h, A ≤ h^d ∧ C*((h+1)*p)^d ≤ (C+1)*(A*p^d) := by
  obtain ⟨y,hy,hz,ha⟩ := root_interval hd room
  refine ⟨y+1,ha,?_⟩
  have lower : d*2 ≤ y := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos C)) hy
  have good : C*y ≤ (C+1)*(y-d*2) := by
    rw [Nat.mul_sub,Nat.succ_mul]
    omega
  have up : C*(y+2)^d ≤ (C+1)*A := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < y by omega)
    rw [← Nat.mul_assoc,Nat.mul_comm y C]
    apply Nat.le_trans (Nat.mul_le_mul_right _ good)
    rw [Nat.mul_assoc, Nat.mul_left_comm y (C+1)]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (two_letters lower) (Nat.mul_le_mul_left _ hz))
  rw [Nat.mul_pow,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ up

theorem reserve_large (hn : 2 ≤ n) (hd : d ≤ n^8) :
    ((n^4/4+1)*(d*2))^d ≤ (n^12)^(n^8) := by
  have dbl : (n^4/4+1)*2 ≤ n^4 := by
    have h := Nat.pow_le_pow_left hn 4
    omega
  have le : (n^4/4+1)*(d*2) ≤ n^12 := by
    rw [Nat.mul_comm d,← Nat.mul_assoc,show n^12 = n^4*n^8 by rw [← Nat.pow_add]]
    exact Nat.mul_le_mul dbl hd
  exact Nat.le_trans (Nat.pow_le_pow_left le _) (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) hd)

universe u
variable {K : Type u} [Field K] {I J : Type}

theorem Pass.fits_of_space (a : Pass K I J)
    (hp : a.p ≤ P) (hd : 0 < a.d) (size : a.d ≤ W)
    (reserve : ((C+1)*(a.d*2))^a.d ≤ t) (pos : 0 < C)
    (space : (C+1)*(t*a.enumeration.size*a.p^a.d) ≤ C*N) : a.Fits t N P W := by
  have nz : 0 < a.enumeration.size := List.length_pos_of_mem (a.enumeration.covers a.base)
  obtain ⟨h,fit,bound⟩ := round_spare (p := a.p) hd
    (Nat.le_trans reserve (Nat.le_mul_of_pos_right _ nz))
  exact ⟨hp,size,h,fit,Nat.le_of_mul_le_mul_left (Nat.le_trans bound space) pos⟩

end ThinMatmul.Layer
