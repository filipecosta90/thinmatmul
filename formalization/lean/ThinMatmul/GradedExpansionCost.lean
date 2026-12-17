import ThinMatmul.GradedExpansion

/-!
# Counting stopped paths without factor indices

Give every changed factor weight 1/x. The total weight at each step
is at most (1+P/x)^t, where P counts alternative predecessors per
factor. Choosing x ≥ 2nP bounds the total path weight by 2^t through
n steps. The proof below clears all denominators. In particular,
the base of the power charged per change does not grow with t.
-/

namespace ThinMatmul.GradedExpansion.Plan
open Lean.Grind ThinMatmul.WeightedRows
universe u
variable {K : Type u} {S : Type} {t P n x : Nat}

def charge (x : Nat) (i : Option (Fin P)) : Nat := if i.isSome then 1 else x

theorem letter_mass (P x : Nat) : ((letters P).map (charge x)).sum = x + P := by
  simp [letters, charge, Function.comp_def, List.map_const', List.sum_replicate_nat]

theorem move_mass (e : Move P) (x : Nat) : weight (charge x) e = x^(e.length - changes e) := by
  induction e with
  | nil => simp [weight, changes]
  | cons i l ih =>
    change charge x i * weight (charge x) l = _
    have bound : changes l ≤ l.length := List.countP_le_length
    rw [ih]
    cases i with
    | none =>
      rw [show changes (none::l) = changes l by simp [changes], List.length_cons,
        show l.length+1-changes l = l.length-changes l+1 by omega, Nat.pow_succ']
      rfl
    | some i =>
      rw [show changes (some i::l) = changes l + 1 by simp [changes], List.length_cons,
        Nat.add_sub_add_right]
      exact Nat.one_mul _

private theorem filtered_mass {T : Type} (l : List T) (f : T → Nat) (test : T → Bool) :
    ((l.filter test).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    split
    · rw [List.map_cons, List.sum_cons]
      exact Nat.add_le_add_left ih _
    · omega

variable (p : Plan K S t P)

theorem edge_mass (j : Nat) (s : S) (x : Nat) :
    ((p.edges j s).map (fun e => x^(t-changes e))).sum ≤ (x+P)^t := by
  apply Nat.le_trans (filtered_mass _ _ _)
  apply Nat.le_of_eq
  rw [← letter_mass P x, ← word_mass]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  rw [move_mass, ((mem_words _ _ _).mp he).1]

variable [CommRing K]

private theorem weighted_sum {T : Type} (l : List T) (a b : Nat) (f g : T → Nat)
    (h : ∀ i ∈ l, f i * a ≤ b * g i) :
    (l.map f).sum * a ≤ b * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
    exact Nat.add_le_add (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem i hj))

theorem weighted_bound (hx : 0 < x) (n : Nat) (s : S) :
    (p.expand n s).length * x^(n*t) ≤ (x+P)^(n*t) * x^(p.spend n s) := by
  induction n generalizing s with
  | zero => simp [expand, spend]
  | succ n ih =>
    rw [expand, spend]
    split
    · simp only [List.length_singleton, Nat.one_mul, Nat.pow_zero, Nat.mul_one]
      exact Nat.pow_le_pow_left (Nat.le_add_right _ _) _
    · rename_i live
      let k := p.spend (n+1) s
      change _ ≤ (x+P)^((n+1)*t) * x^(maximum _ _)
      rw [show maximum (fun e => changes e + p.spend n (p.prev n s e)) (p.edges n s) = k by
        unfold k; rw [spend, ite_eq_right live]]
      rw [List.length_flatMap, Nat.succ_mul, Nat.pow_add, Nat.pow_add, Nat.mul_right_comm
        ((x+P)^(n*t))]
      apply Nat.le_trans _ (Nat.mul_le_mul_left _ (p.edge_mass n s x))
      apply weighted_sum
      intro e he
      rw [List.length_map, ← Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_right _ (ih (p.prev n s e)))
      rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right hx
      have sub : changes e + p.spend n (p.prev n s e) ≤ k := p.spend_step n s live e he
      omega

private theorem step_ratio (x P n : Nat) (fit : n*P ≤ x) :
    (x-n*P) * (x+P)^n ≤ x * x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul] at fit ⊢
    have link : (x-(n*P+P)) * (x+P) ≤ (x-n*P) * x := by
      have e : x-n*P = (x-(n*P+P)) + P := by omega
      rw [e, Nat.mul_add, Nat.add_mul, Nat.mul_comm P x]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right P (Nat.sub_le _ _)) _
    rw [Nat.pow_succ', Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ link)
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (ih (by omega))

theorem ratio (hx : 0 < x) (fit : 2*(n*P) ≤ x) (t : Nat) :
    (x+P)^(n*t) ≤ 2^t * x^(n*t) := by
  have one : (x+P)^n ≤ 2 * x^n := by
    have h := step_ratio x P n (by omega)
    apply Nat.le_of_mul_le_mul_left _ hx
    apply Nat.le_trans (Nat.mul_le_mul_right _ (show x ≤ 2*(x-n*P) by omega))
    rw [Nat.mul_assoc, Nat.mul_left_comm x 2]
    exact Nat.mul_le_mul_left _ h
  rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left one _

theorem path_count (hx : 0 < x) (fit : 2*(n*P) ≤ x) (s : S) :
    (p.expand n s).length ≤ 2^t * x^(p.spend n s) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hx (n := n*t))
  apply Nat.le_trans (p.weighted_bound hx n s)
  rw [Nat.mul_right_comm (2^t)]
  exact Nat.mul_le_mul_right _ (ratio hx fit t)

end ThinMatmul.GradedExpansion.Plan
