import GroupRefreshUnion

/-! Compatibility of the all-interval event with a predetermined
grouping and the original fixed-target probability law. -/
set_option autoImplicit false
set_option maxHeartbeats 1190000
noncomputable section
namespace ThinMatmul.Border.Refresh
open Real
open scoped Classical
variable {z : Fin 3 → ℝ} {ts : List ℝ} {C : ℝ} {r n ℓ : ℕ}

def Winner (z : Fin 3 → ℝ) (C : ℝ) (r ℓ n : ℕ)
    (ts : List ℝ) (o : Fin 3) (w : Path) : Prop :=
  (∀ i, |rewards i ts o w - targetGain z i*n| ≤ C) ∧ Uniform z (max C 4096) r ℓ n ts o w

theorem Uniform.locate {o : Fin 3} {w : Path} (h : Uniform z C r ℓ n ts o w)
    (len : ts.length=n*r) {s j : ℕ} (fit : s+j≤n) (i : Fin 3) :
    Good z C ℓ j i ((ts.drop (s*r)).take (j*r))
      (lastMark o (w.take (s*r))) ((w.drop (s*r)).take (j*r)) :=
  h (⟨s,by omega⟩,⟨j,by omega⟩,i) ((Nat.mul_le_mul_right _ fit).trans_eq len.symm)

private theorem take_zip {A B : Type} (a : List A) (b : List B) (s : ℕ) :
    (a.zip b).take s = (a.take s).zip (b.take s) := List.take_zipWith

private theorem drop_zip {A B : Type} (a : List A) (b : List B) (s : ℕ) :
    (a.zip b).drop s = (a.drop s).zip (b.drop s) := List.drop_zipWith

theorem Winner.success {o : Fin 3} {groups : List ℕ} {ys : List (Fin 3)} {w : List Bool}
    (h : Winner z C r ℓ groups.sum ts o (ys.zip w)) (len : ts.length=groups.sum*r)
    (equal : ys.length=ts.length) :
    Success z (max C 4096) r ℓ groups o (ts.zip ys) w := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [← rewards_zip]
    exact (h.1 i).trans (le_max_left ..)
  · intro s t eq i
    have fit : 0+s.sum ≤ groups.sum := by simp [eq]
    have low := (h.2.locate len fit i).lo
    simpa only [Nat.zero_mul,List.drop_zero,List.take_zero,lastMark,take_zip,
      rewards_zip] using low
  intro s t j eq i
  have fit : s.sum+j ≤ groups.sum := by simp [eq]
  have ok := h.2.locate len fit i
  have e : (ys.take (s.sum*r)).length=(ts.take (s.sum*r)).length := by simp [equal]
  simpa only [drop_zip,take_zip,lastMark_zip o (ts.take (s.sum*r)) _ _ e,rewards_zip,
    swaps_zip] using And.intro ok.hi ok.count

theorem fixed_on_zip {ys : List (Fin 3)} (ht : Ready ts)
    {f g : List Bool → ℝ} (h : ∀ w, f w ≤ g w) : fixed (ts.zip ys) f ≤ fixed (ts.zip ys) g := by
  induction ts generalizing ys f g with
  | nil => exact h []
  | cons t ts ih =>
    cases ys with
    | nil => exact h []
    | cons j ys =>
      rw [List.zip_cons_cons,fixed,fixed]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih ht.tail (fun _ => h _))
        (by linarith [ht.head.2])) (mul_le_mul_of_nonneg_left (ih ht.tail (fun _ => h _)) ht.head.1)

theorem winner_to_fixed (hz : Valid z) (ht : Ready ts) (C : ℝ) (ℓ : ℕ)
    (groups : List ℕ) (len : ts.length=groups.sum*r) :
    ∃ (o : Fin 3) (ys : List (Fin 3)), ys.length=ts.length ∧
      (∑ j, z j*expect z ts (fun w => flag (Winner z C r ℓ groups.sum ts j w))) ≤
        goodMass z (max C 4096) r ℓ groups o (ts.zip ys) := by
  obtain ⟨o,ys,e,h⟩ := expect_start hz ts (fun j w => flag (Winner z C r ℓ groups.sum ts j w))
  refine ⟨o,ys,e,h.trans (fixed_on_zip ht ?_)⟩
  intro w
  by_cases win : Winner z C r ℓ groups.sum ts o (ys.zip w)
  · simp [flag_true win,win.success len e]
  rw [flag_false win]
  split <;> norm_num

end ThinMatmul.Border.Refresh
