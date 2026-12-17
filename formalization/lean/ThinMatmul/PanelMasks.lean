import ThinMatmul.PanelCost

/-!
# Separated digit sets without real entropy bounds

Pair positions and select one of each pair. Against any binary center,
give a word weight 3 for every matching bit, 1 for every differing bit.
With 8m bits the total weight is 4^(8m), and a ball of radius 2m has
at most 2^(7m) elements by the integer inequality 4^8 ≤ 3^6 2^7.
Greedy deletion thus constructs the family required in Appendix A.
-/

namespace ThinMatmul.Panel
open ThinMatmul.DisjointRecovery

variable {n m t : Nat}

theorem card_split {k : Nat} (S : Mask (n+k)) :
    card S = card (fun i => S (Fin.castAdd k i)) + card (fun i => S (Fin.natAdd n i)) := by
  have eq : List.finRange (n+k) =
      (List.finRange n).map (Fin.castAdd k) ++ (List.finRange k).map (Fin.natAdd n) := by
    have e : ∀ j, List.finRange j = List.ofFn id := by intro j; rfl
    rw [e, e n, e k, List.ofFn_add, List.map_ofFn, List.map_ofFn]
    rfl
  rw [card, eq, List.countP_append, List.countP_map, List.countP_map]
  rfl

def paired (x : Mask n) : Mask (n+n) :=
  Fin.addCases (motive := fun _ => Bool) x (compl x)

theorem paired_size (x : Mask n) :
    2 * card (paired x) = n+n := by
  rw [card_split]
  simp only [paired, Fin.addCases_left, Fin.addCases_right]
  change 2 * (card x + card (compl x)) = n+n
  have := card_compl x
  omega

def dist (x y : Mask n) := card (diff x y) + card (diff y x)

theorem paired_diff (x y : Mask n) :
    card (diff (paired x) (paired y)) = dist x y := by
  rw [card_split]
  have right : diff (compl x) (compl y) = diff y x := by
    funext i
    simp [diff,compl,Bool.and_comm]
  simp only [diff, paired, Fin.addCases_left,Fin.addCases_right]
  exact congrArg (card (diff x y) + ·) (congrArg card right)

def push (b : Bool) (x : Mask n) : Mask (n+1) :=
  Fin.cases (motive := fun _ => Bool) b x

def binary : (n : Nat) → List (Mask n)
  | 0 => [fun _ => false]
  | n+1 => (binary n).map (push false) ++ (binary n).map (push true)

theorem binary_length (n : Nat) : (binary n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binary, ih, Nat.pow_succ, Nat.mul_two]

theorem dist_symm (x y : Mask n) : dist x y = dist y x := Nat.add_comm _ _

theorem dist_self (x : Mask n) : dist x x = 0 := by
  have e : diff x x = fun _ => false := by funext i; simp [diff]
  simp [dist,e,card]

theorem dist_push (x : Mask (n+1)) (b : Bool) (y : Mask n) :
    dist x (push b y) =
      dist (fun i => x i.succ) y + (if x 0 = b then 0 else 1) := by
  unfold dist card
  rw [List.finRange_succ]
  simp only [List.countP_cons,List.countP_map, Function.comp_def,diff,push, Fin.cases_zero,
    Fin.cases_succ]
  unfold diff
  rcases Bool.eq_false_or_eq_true (x 0) with h|h <;> cases b <;> simp [h] <;> omega

theorem dist_le (x y : Mask n) : dist x y ≤ n := by
  induction n with
  | zero => simp [dist,card]
  | succ n ih =>
    have eq : y = push (y 0) (fun i => y i.succ) := by
      funext i; cases i using Fin.cases <;> simp [push]
    rw [eq,dist_push]
    have := ih (fun i => x i.succ) (fun i => y i.succ)
    split <;> omega

def weight (x y : Mask n) := 3^(n - dist x y)

theorem weight_push (x : Mask (n+1)) (b : Bool) (y : Mask n) :
    weight x (push b y) =
      weight (fun i => x i.succ) y * (if x 0 = b then 3 else 1) := by
  rw [weight,weight,dist_push]
  have h := dist_le (fun i => x i.succ) y
  split
  · rw [← Nat.pow_succ]; congr 1; omega
  · rw [Nat.mul_one]; congr 1; omega

theorem weight_both (x : Mask (n+1)) (l : List (Mask n)) :
    ((l.map (push false)).map (weight x)).sum +
    ((l.map (push true)).map (weight x)).sum =
      (l.map (weight (fun i => x i.succ))).sum * 4 := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons, weight_push]
    cases h : x 0 <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true,ite_false] <;> omega

theorem weight_total (x : Mask n) :
    ((binary n).map (weight x)).sum = 4^n := by
  induction n with
  | zero => simp [binary, weight]
  | succ n ih => rw [binary, List.map_append, List.sum_append, weight_both, ih, Nat.pow_succ]

def bad (x y : Mask n) := decide (4 * dist x y < n)

theorem bad_cost (x : Mask (8*m)) (l : List (Mask (8*m))) :
    l.countP (bad x) * 3^(6*m) ≤ (l.map (weight x)).sum := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.countP_cons, List.map_cons, List.sum_cons]
    split
    next h =>
      have hxy : 4 * dist x y < 8*m := of_decide_eq_true h
      have a : 3^(6*m) ≤ weight x y := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add a ih
    next => exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem ball_bound (x : Mask (8*m)) :
    (binary (8*m)).countP (bad x) ≤ 2^(7*m) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 3) (n := 6*m))
  apply Nat.le_trans (bad_cost x _)
  rw [weight_total, Nat.pow_mul, Nat.pow_mul 2, Nat.pow_mul 3, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) m

/-- At most k deletions. The center itself is discarded as soon as the
    bit length is positive. -/
def greedy : Nat → List (Mask n) → List (Mask n)
  | 0, _ => []
  | _+1, [] => []
  | k+1, x::l => x :: greedy k ((x::l).filter fun y => !(bad x y))

theorem greedy_subset (k : Nat) (l : List (Mask n)) : greedy k l ⊆ l := by
  induction k generalizing l with
  | zero => simp [greedy]
  | succ k ih =>
    cases l with
    | nil => simp [greedy]
    | cons x l =>
      rw [greedy]
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · simp
      · exact (List.mem_filter.mp (ih _ hy)).1

theorem deleted (l : List (Mask n)) (x : Mask n) :
    ((l.filter fun y => !(bad x y)).length + l.countP (bad x)) = l.length := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    cases e : bad x y <;> simp [e] <;> omega

theorem greedy_length (k : Nat) (l : List (Mask (8*m)))
    (sublist : l.Sublist (binary (8*m))) (many : k * 2^(7*m) ≤ l.length) :
    (greedy k l).length = k := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    cases l with
    | nil =>
      have : 0 < (k+1) * 2^(7*m) := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
      rw [List.length_nil] at many
      omega
    | cons x l =>
      rw [greedy, List.length_cons]
      congr 1
      apply ih _ (List.filter_sublist.trans sublist)
      have bound := Nat.le_trans sublist.countP_le (ball_bound x)
      have eq := deleted (x::l) x
      rw [Nat.succ_mul] at many
      omega

theorem greedy_far (k : Nat) (l : List (Mask n)) :
    (greedy k l).Pairwise (fun x y => n ≤ 4 * dist x y) := by
  induction k generalizing l with
  | zero => simp [greedy]
  | succ k ih =>
    cases l with
    | nil => simp [greedy]
    | cons x l =>
      rw [greedy,List.pairwise_cons]
      refine ⟨?_, ih _⟩
      intro y hy
      have e := (List.mem_filter.mp (greedy_subset _ _ hy)).2
      simpa [bad] using e

theorem paired_nodup (pos : 0 < n) (l : List (Mask n))
    (far : l.Pairwise (fun x y => n ≤ 4 * dist x y)) :
    (l.map paired).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp _ far
  intro x y h he
  have a := paired_diff x y
  rw [he,paired_diff,dist_self] at a
  omega

theorem paired_sep (pos : 0 < n) (l : List (Mask n))
    (far : l.Pairwise (fun x y => n ≤ 4 * dist x y)) :
    Separated (l.map paired) := by
  refine ⟨by omega, ?_, ?_⟩
  · intro S hs
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hs
    exact paired_size x
  · intro S hs T ht ne
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
    clear hs ht
    rw [paired_diff]
    have h : n ≤ 4 * dist x y := by
      induction l with
      | nil => simp at hx
      | cons a l ih =>
        obtain ⟨ha,tail⟩ := List.pairwise_cons.mp far
        rcases List.mem_cons.mp hx with ex|xin <;> rcases List.mem_cons.mp hy with ey|yin
        · exact False.elim (ne (congrArg paired (ex.trans ey.symm)))
        · rw [ex]; exact ha y yin
        · rw [dist_symm, ey]; exact ha x xin
        · exact ih tail xin yin
    omega

/-- Family of 2^m masks on any positive multiple 16m of digits. -/
theorem masks (m : Nat) (pos : 0 < m) {t : Nat} (size : t = 16*m) :
    ∃ ss : List (Mask t), ss.length = 2^m ∧ ss.Nodup ∧ Separated ss := by
  have esize : t = 8*m + 8*m := by omega
  clear size
  subst t
  let l := greedy (2^m) (binary (8*m))
  have len : l.length = 2^m := by
    apply greedy_length _ _ (List.Sublist.refl _)
    rw [binary_length, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have far : l.Pairwise (fun x y => 8*m ≤ 4*dist x y) := greedy_far _ _
  exact ⟨l.map paired, by rw [List.length_map,len],
    paired_nodup (by omega) l far, paired_sep (by omega) l far⟩

end ThinMatmul.Panel
