import ThinMatmul.GroupingCostTransfer

/-!
# A common integer saving for the rectangular step

For q = floor(x / t) and n ≤ t ≤ 2n the short-list saving
floor(q / n²) covers floor(x / (4n³)). The column width can use
the exact integer root or any sufficiently large admissible panel.
-/
namespace ThinMatmul.GroupingCost
variable {n t q x C D u v m X Y T E B R r z A g e : Nat}

theorem saving (hn : 0 < n) (lo : n ≤ t) (hi : t ≤ 2*n)
    (hq : q = x/t) (pos : 0 < q) :
    x/(4*n^3) ≤ q/n^2 ∧ q/n^2 ≤ q ∧ n*q ≤ x ∧ x ≤ 4*n*q := by
  have ht := Nat.lt_of_lt_of_le hn lo
  have a : n*q ≤ x := by
    rw [hq,Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ lo) (Nat.div_mul_le_self ..)
  have b : x ≤ 4*n*q := by
    have e := Nat.div_add_mod x t
    have l := Nat.mod_lt x ht
    rw [← hq] at e
    have k := Nat.mul_le_mul hi (show q+1 ≤ 2*q by omega)
    grind
  refine ⟨?_,Nat.div_le_self ..,a,b⟩
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos hn)).mpr
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 4) hn)
  have floor := Nat.div_mul_le_self x (4*n^3)
  grind

theorem ceiling_area (hx : T ≤ X-1) (hy : T ≤ Y-1) (px : 0 < X) (py : 0 < Y)
    (pos : 0 < T) (area : (X-1)*(Y-1) ≤ A) : Close T 3 (X*Y) A := by
  have bound := ((floor_side hx).mul (floor_side hy) pos).raise area
  rw [Nat.sub_add_cancel px,Nat.sub_add_cancel py] at bound
  exact bound

theorem list_count (size : g ≤ B+e) (extra : e*T ≤ B*E) : Close T E g B := by
  have h := Nat.mul_le_mul_right T size
  unfold Close
  rw [Nat.mul_add]
  rw [Nat.add_mul] at h
  omega

theorem panel_size (fit : q ≤ C) (small : T ≤ 2^q)
    (room : 2^(C+C) ≤ m) (square : m*m ≤ min u v)
    (terms : R ≤ B*2^C) (vectors : r+z ≤ B*2^C) :
    T ≤ m ∧ R*T ≤ B*m ∧ r+z ≤ B*m ∧ q ≤ u*v := by
  have seq := Nat.pow_le_pow_right (by decide : 0 < 2) fit
  have cap := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_add_right C C)) room
  have gap : T ≤ 2^C := Nat.le_trans small seq
  have reduce : m ≤ m*m := Nat.le_mul_of_pos_right _
    (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) cap)
  have h := Nat.le_trans reduce square
  have up : 0 < u := Nat.lt_of_lt_of_le (Nat.two_pow_pos C)
    (Nat.le_trans cap (Nat.le_trans h (Nat.min_le_left ..)))
  refine ⟨Nat.le_trans gap cap,?_,Nat.le_trans vectors (Nat.mul_le_mul_left B cap),?_⟩
  · refine Nat.le_trans (Nat.mul_le_mul terms gap) ?_
    rw [Nat.mul_assoc,← Nat.pow_add]
    exact Nat.mul_le_mul_left _ room
  · exact Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self))
      (Nat.le_trans seq (Nat.le_trans cap (Nat.le_trans (Nat.le_trans h (Nat.min_le_right ..))
        (Nat.le_mul_of_pos_left _ up))))

set_option exponentiation.threshold 262144 in
theorem panel_floor (large : 2^((C+C)*262144) ≤ min u v)
    (under : m^262144 ≤ min u v) (over : min u v < (m+1)^262144) :
    2^(C+C) ≤ m ∧ m*m ≤ min u v := by
  have fit : 2^(C+C) ≤ m := by
    apply Nat.le_of_not_gt
    intro lt
    have impossible := Nat.pow_le_pow_left lt 262144
    rw [← Nat.pow_mul] at impossible
    exact (Nat.not_lt_of_ge (Nat.le_trans impossible large)) over
  have pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) fit
  refine ⟨fit,?_⟩
  rw [← Nat.pow_two]
  exact Nat.le_trans
    (Nat.pow_le_pow_right pos (by decide : 2 ≤ 262144)) under

end ThinMatmul.GroupingCost
