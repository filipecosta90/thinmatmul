import BorderDiscount
import BorderArea

/-! Sum of the assigned path probabilities and exact accounting for
a filter. The proof handles the deterministic output hits as well. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ThinMatmul.Border
variable {I J : Type} {s : ℕ} {l : List I}

theorem totalWeight.map (l : List I) (f : I → J) (w : J → ℝ) :
    totalWeight (l.map f) w = totalWeight l (fun i => w (f i)) := by
  rw [totalWeight,List.map_map];rfl

theorem totalWeight.eq (l : List I) {p q : I → ℝ} (h : ∀ i ∈ l, p i = q i) :
    totalWeight l p = totalWeight l q :=
  congrArg List.sum (List.map_congr_left h)

theorem totalWeight.append (l r : List I) (p : I → ℝ) :
    totalWeight (l++r) p = totalWeight l p + totalWeight r p := by
  simp [totalWeight]

theorem totalWeight.plus (l : List I) (p q : I → ℝ) :
    totalWeight l (fun i => p i + q i) = totalWeight l p + totalWeight l q := by
  unfold totalWeight
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih];ring

theorem totalWeight.filter (l : List I) (keep : I → Bool) (p : I → ℝ) :
    totalWeight (l.filter keep) p = totalWeight l (fun i => if keep i then p i else 0) := by
  unfold totalWeight
  induction l with
  | nil => rfl
  | cons x l ih => cases e : keep x <;> simp [e,ih]

theorem totalWeight.split (l : List I) (keep : I → Bool) (p : I → ℝ) :
    totalWeight l p = totalWeight (l.filter keep) p +
      totalWeight (l.filter (fun i => !keep i)) p := by
  rw [← totalWeight.append]
  exact ((List.filter_append_perm keep l).map p).sum_eq.symm

theorem totalWeight.flats (l : List I) (g : I → List J) (w : J → ℝ) :
    totalWeight (l.flatMap g) w = totalWeight l (fun i => totalWeight (g i) w) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,append,ih];rfl

def Tree.prob (t : Tree) (w : List Bool) := t.mass 0 w * t.mass 1 w * t.mass 2 w

theorem Tree.branch (t : Tree) (b : Bool) (w : List Bool) :
    t.prob (b::w) = (if b then 1-(t []).left else (t []).left) * (t.child b).prob w := by
  unfold prob
  rw [mass,mass,mass]
  rcases (show (t []).held = 0 ∨ (t []).held = 1 ∨ (t []).held = 2 by omega) with e|e|e <;>
    simp [Node.chance,e,mul_left_comm,mul_assoc]

theorem Policy.total {K : Type} [Field K] (P : Policy K) (legal : P.Legal s) :
    totalWeight (P.paths s) P.tree.prob = 1 := by
  induction s generalizing P with
  | zero => simp [Policy.paths,totalWeight,Tree.prob,Tree.mass]
  | succ s ih =>
    have h (b) : (P.child b).Legal s := fun w hw => legal (b::w) (by simpa)
    have e (b : Bool) :
        totalWeight (((P.child b).paths s).map (b::·)) P.tree.prob =
          if b then 1-(P.tree []).left else (P.tree []).left := by
      rw [totalWeight.map]
      simp_rw [Tree.branch]
      rw [totalWeight.factor]
      change _ * totalWeight _ (P.child b).tree.prob = _
      rw [ih _ (h b),mul_one]
    rw [Policy.paths]
    cases act : P.task [] with
    | none =>
      have c := legal [] (by simp)
      simp only [Policy.condition,act] at c
      exact (e false).trans c.1
    | some m =>
      change totalWeight (_ ++ _) _ = _
      rw [totalWeight.append,e,e]
      simp

theorem Series.probability (S : Series s) :
    totalWeight ((S.policy ℚ).paths s) S.prob = 1 := (S.policy ℚ).total (S.legal ℚ)

theorem Series.filtered (S : Series s) (keep : List Bool → Bool) :
    totalWeight (S.selected keep) S.prob +
      totalWeight (S.selected (fun i => !keep i)) S.prob = 1 := by
  rw [selected,selected,← totalWeight.split,S.probability]

theorem Series.mass_le (S : Series s) (keep : List Bool → Bool) :
    totalWeight (S.selected keep) S.prob ≤ 1 := by
  rw [← S.filtered keep]
  exact le_add_of_nonneg_right (totalWeight.nonnegative _ (fun i _ => S.positive_probability i))

end ThinMatmul.Border
