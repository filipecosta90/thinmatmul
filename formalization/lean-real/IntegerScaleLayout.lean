import IntegerScale

/-! Choose the least number of copies meeting both the side and the
minimum-panel requirements. These integer counts can only reduce
the padding in an admissible real-valued fill. -/
set_option autoImplicit false
namespace ThinMatmul.IntegerScale
open Cascade ShortListScale
variable {W a b n q M B u v : ℕ} {x y K : ℝ} {F : Formula}

def arrays (P U V : ℕ) := max P ((U+V-1)/V)

def tiles (a b W I Z B q : ℕ) :=
  arrays (2^(B*q)) (root a b W) (root a b I * Z)

theorem minimal {U V P z : ℕ} (hp : 0 < U) (small : P ≤ z) (cover : U ≤ V*z) :
    U ≤ V * arrays P U V ∧ P ≤ arrays P U V ∧ arrays P U V ≤ z := by
  have p : 0 < V := Nat.pos_of_mul_pos_right (hp.trans_le cover)
  have e (t : ℕ) : (U+V-1)/V ≤ t ↔ U ≤ V*t := by
    rw [←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul p,Nat.succ_mul,mul_comm t V]
    omega
  exact ⟨(e _).mp (le_max_right ..),le_max_left ..,max_le small ((e z).mpr cover)⟩

noncomputable def ratio (a b : ℕ) : ℝ := (b:ℝ)/((a:ℝ)+b)

theorem row_size (p : 0 < a+b) (hw : vol x = W) (wp : 0 < W) :
    root a (a+b) W = side (2*(1-ratio a b)) x := by
  have t : 0 < (a:ℝ)+b := by exact_mod_cast p
  rw [root_eq p (Nat.le_add_right ..) hw wp,ratio,Nat.cast_add,
    show (a:ℝ)/(a+b) = 1-b/((a:ℝ)+b) by field_simp; ring]

theorem col_size (p : 0 < a+b) (hw : vol x = W) (wp : 0 < W) :
    root b (a+b) W = side (2*ratio a b) x := by
  rw [root_eq p (Nat.le_add_left ..) hw wp,ratio,Nat.cast_add]

theorem layout (p : 0 < a+b) (hw : vol x = W) (wp : 0 < W) (fp : 0 < F.I)
    (f : Fill F n q M B K (ratio a b) x y u v) :
    Fill F n q M B K (ratio a b) x y
      (tiles a (a+b) W F.I F.x B q) (tiles b (a+b) W F.I F.y B q) := by
  obtain ⟨rows,rl,ru⟩ := minimal (side_pos _ _) (le_min_iff.mp f.arrays).1 f.rows
  obtain ⟨cols,cl,cu⟩ := minimal (side_pos _ _) (le_min_iff.mp f.arrays).2 f.cols
  rw [tiles,tiles,row_size p hw wp,row_size p f.size fp,col_size p hw wp,col_size p f.size fp]
  refine ⟨f.small,f.big,f.size,rows,cols,le_min rl cl,?_,f.width⟩
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (Nat.cast_le.mpr ru) (Nat.cast_le.mpr cu) (by positivity) (by positivity))
    (by positivity)) f.pad

end ThinMatmul.IntegerScale
