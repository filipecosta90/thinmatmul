import ThinMatmul.SingleRunLoss

/-! All three runs fit in the initial copies. No entropy estimate or
real-valued logarithm is required for this part of Appendix E. -/
namespace ThinMatmul.SingleRun
open Population (ell r ell_pos mesh_size level_ell)
open PackedHistory (Batch width)
variable {n d M s I : Nat} {l : List Batch} {gs : Lists}

def admissible (n : Nat) (l : List Batch) := ∀ b ∈ l, b.s ≤ radix n

theorem Trace.each (a : Trace s n M) (hn : 257 ≤ n) (hm : M^2 ≤ n)
    (hu : d ≤ n^5) (hs : s ≤ 2*d) (hl : l ∈ a.lists) :
    admissible n l ∧ digits n l ≤ r n*ell n*(12*d) := by
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp hl
  have bound : s ≤ 2*n^5 := by omega
  constructor
  · intro b hb
    obtain ⟨j,_,h⟩ := List.mem_flatMap.mp hb
    exact Nat.le_trans (a.interval_width (by omega) hm bound h).1
      (Nat.le_trans bound (radix_size n).2)
  · exact Nat.le_trans (a.totals (by omega) hm bound u).1
      (Nat.mul_le_mul (PackedPool.group_length (level_ell n).1 (ell_pos n)
        (List.mem_reverse.mp h)) (by omega))

theorem Three.each (a : Three n d M) (hn : 257 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (hl : l ∈ a.lists) :
    admissible n l ∧ digits n l ≤ r n*ell n*(12*d) := by
  have bound : n ≤ d := Nat.le_trans (Nat.le_mul_of_pos_right _ (mesh_size hn).1)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (ell_pos _)) hd)
  have eq := (partition (by omega) bound).total
  rcases List.mem_append.mp hl with h|h
  · rcases List.mem_append.mp h with h|h
    · exact a.a.each hn hm hu (by omega) h
    · exact a.b.each hn hm hu (by omega) h
  · exact a.c.each hn hm hu (by omega) h

theorem price_bits (h : admissible n l) :
    price n l ≤ 2^(overhead n l+40*ell n*digits n l) := by
  rw [Nat.pow_add,Nat.pow_mul]
  exact Nat.le_trans (price_bound h) (Nat.mul_le_mul_left _ (rank_bits _ _))

theorem charge_member (h : l ∈ gs) : overhead n l ≤ loss n gs := by
  induction gs with
  | nil => simp at h
  | cons x xs ih =>
    rw [show loss n (x::xs) = overhead n x+1+loss n xs by rfl]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h; omega

theorem initial_copies (a : Three n d M) (hn : 257 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5)
    (start : 2^(21008*d*(r n*ell n)*ell n) ≤ I) :
    ready n I a.lists ∧ I ≤ 2^(10264*d)*run n I a.lists := by
  have m := total_loss a hn hm hd hu
  have h₁ : d ≤ d*(r n*ell n)*ell n := Nat.le_trans (Nat.le_mul_of_pos_right _
    (Nat.mul_pos (mesh_size hn).1 (ell_pos _))) (Nat.le_mul_of_pos_right _ (ell_pos _))
  let K := 10264*d + 40*ell n*(r n*ell n*(12*d))
  have room : ∀ l ∈ a.lists, price n l ≤ 2^K := by
    intro l h
    obtain ⟨small,bound⟩ := a.each hn hm hd hu h
    exact Nat.le_trans (price_bits small) (Nat.pow_le_pow_right (by decide) (Nat.add_le_add
      (Nat.le_trans (charge_member h) m) (Nat.mul_le_mul_left _ bound)))
  have init : 2^(loss n a.lists + K) ≤ I := by
    apply Nat.le_trans _ start
    apply Nat.pow_le_pow_right (by decide)
    have e : 40*ell n*(r n*ell n*(12*d)) = 480*(d*(r n*ell n)*ell n) := by
      rw [show 480=40*12 by decide]
      ac_rfl
    unfold K
    rw [e,Nat.mul_assoc 21008,Nat.mul_assoc 21008]
    omega
  obtain ⟨ok,h⟩ := paid (fun _ h => (a.each hn hm hd hu h).1) room init
  exact ⟨ok,Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) m))⟩

theorem prices (small : ∀ l ∈ gs, admissible n l) :
    (gs.map (price n)).prod ≤ 2^(loss n gs+40*ell n*totalDigits n gs) := by
  induction gs with
  | nil => simp [loss,totalDigits,digits]
  | cons l gs ih =>
    rw [List.map_cons,List.prod_cons]
    apply Nat.le_trans (Nat.mul_le_mul (price_bits (small l List.mem_cons_self))
      (ih (fun l h => small l (List.mem_cons_of_mem _ h))))
    rw [← Nat.pow_add,show loss n (l::gs) = overhead n l+1+loss n gs by rfl,
      show totalDigits n (l::gs) = digits n l + totalDigits n gs by
        simp [totalDigits,digits],Nat.mul_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem all_prices (a : Three n d M) (hn : 257 ≤ n) (hm : M^2 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) :
    (a.lists.map (price n)).prod ≤ 2^(10744*(n*d*ell n)) := by
  apply Nat.le_trans (prices (fun _ h => (a.each hn hm hd hu h).1))
  apply Nat.pow_le_pow_right (by decide)
  have m := total_loss a hn hm hd hu
  have e := Nat.mul_le_mul_left (40*ell n) (three_counts a hn hm hd hu).2.2.1
  have bound : d ≤ n*d*ell n := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < n))
    (Nat.le_mul_of_pos_right _ (ell_pos _))
  rw [show 40*ell n*(12*(n*d)) = 480*(n*d*ell n) by
    rw [show 480=40*12 by decide]; ac_rfl] at e
  omega

theorem ranks_le_price (n : Nat) (l : List Batch) : ranks l ≤ price n l := by
  have monotone : ∀ a i, left n l a i ≤ 1 * PackedReserve.reserve n (out n l) a i := by
    intro a i
    have p := (positive n l a i).2
    rw [Nat.one_mul,PackedReserve.reserve,PackedReserve.bar]
    unfold out PackedRestriction.plus
    exact Nat.le_trans (Nat.le_sub_one_of_lt (Nat.lt_add_of_pos_right p)) (Nat.le_add_right _ _)
  have e := wire_bound monotone (columns (radix n) l)
  rw [wire_left (columns_spec.mpr (Nat.le_refl _)),Nat.one_pow,Nat.one_mul] at e
  have pos := price_positive n l
  unfold price PackedReserve.cost PackedRestriction.budget at *
  apply Nat.le_trans (rank_bits n l)
  apply Nat.le_trans e
  apply Nat.le_mul_of_pos_left
  exact Nat.pos_of_ne_zero fun h => by rw [h,Nat.zero_mul] at pos; omega

theorem nonincrease (n I : Nat) (gs : Lists) : run n I gs ≤ I := by
  induction gs generalizing I with
  | nil => exact Nat.le_refl _
  | cons l gs ih =>
    rw [run]
    exact Nat.le_trans (ih _) (Nat.le_trans
      (Nat.mul_le_mul_right _ (ranks_le_price n l)) (Nat.mul_div_le I (price n l)))

end ThinMatmul.SingleRun
