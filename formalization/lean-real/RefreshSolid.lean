import RefreshExact
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Refresh
open Real
noncomputable section
variable {m n k a b c i j : ℕ} {p q x y z : ℝ}
variable {s t w : List (Fin 3)} {l r : List ℕ}

theorem uniform (o i : Fin 3) (n : ℕ) {l : List ℕ} (len : l.length = n) :
    field i (List.replicate n o) l = if o=i then l.sum else 0 := by
  subst n
  induction l with
  | nil => simp [field]
  | cons x l ih =>
    rw [List.length_cons,List.replicate_succ,field,ih,List.sum_cons]
    split <;> simp

theorem one_color (k a : ℕ) (o : Fin 3) :
    boxes k (List.replicate a o) = rows (k*a) a := by
  unfold boxes
  rw [List.length_replicate]
  apply Finset.filter_true_of_mem
  intro l h i
  obtain ⟨e,f,_⟩ := row_iff.mp h
  rw [uniform _ _ _ e,f,List.count_replicate]
  by_cases hi : o=i
  · simp [hi]
  · simp [hi]

def ordered (a b c : ℕ) : List (Fin 3) :=
  List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 2

theorem all_colors (k : ℕ) (h : s.Perm (ordered a b c)) :
    (rows (k*a) a).card*(rows (k*b) b).card*(rows (k*c) c).card ≤ (boxes k s).card := by
  rw [box_count h k,ordered,← one_color k a 0,← one_color k b 1,← one_color k c 2]
  exact le_trans (Nat.mul_le_mul_right _ (boxes_mul ..)) (boxes_mul ..)

theorem end_cut (kp : 0 < k) (a : ℕ) :
    k * (rows (k*(a+1)) (a+1)).card = (k*(a+1)).choose (a+1) := by
  have n := Nat.mul_pos kp (Nat.succ_pos a)
  generalize e : k*(a+1) = m at *
  cases m with
  | zero => omega
  | succ m =>
    rw [rows,count]
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos a)
    rw [mul_right_comm k,e,Nat.add_one_mul_choose_eq]

end
end ThinMatmul.Border.Refresh
