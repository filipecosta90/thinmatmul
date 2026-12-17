import OcMultiStart

/-! Conditional on all reset tapes, concatenate the noninitial runs.
A new root contributes only its own initial delay to the first coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ThinMatmul.Border.Occupancy
open Tail.Toss (times)
variable {ns : List ℕ} {n : ℕ}

theorem times_safe (n : ℕ) : safe (times n) := by
  obtain ⟨bs,_,e,h⟩ := unit_blocks n
  rw [← e];exact safe_flat h

theorem times_total (n : ℕ) : ((times n).map duration).sum = n := by
  obtain ⟨bs,s,e,h⟩ := unit_blocks n
  rw [← e,← s]
  clear s e
  induction bs with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatten_cons,List.map_append,List.sum_append,(h t (by simp)).2.1,
      ih (fun u hu => h u (by simp [hu])),List.length_cons,Nat.cast_succ,add_comm]

/-- Joint law of the initial delay and the remaining list of run durations. -/
def reservoir : List ℕ → ((ℝ × List ℝ) → ℝ) → ℝ
  | [],F => F (0,[])
  | n::ns,F => cuts (times n) (fun w =>
      let t := lengths (times n) w
      reservoir ns (fun z => F (t.1+z.1,t.2++z.2)))

theorem reserve_const (ns : List ℕ) (a : ℝ) : reservoir ns (fun _ => a) = a := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [reservoir,ih,cuts_const]

theorem reserve_add (ns : List ℕ) (F G : (ℝ × List ℝ) → ℝ) :
    reservoir ns (fun z => F z + G z) = reservoir ns F + reservoir ns G := by
  induction ns generalizing F G with
  | nil => rfl
  | cons n ns ih =>
    simp only [reservoir]
    have h (w : List Bool) :=
      ih (fun z => F ((lengths (times n) w).1+z.1,(lengths (times n) w).2++z.2))
        (fun z => G ((lengths (times n) w).1+z.1,(lengths (times n) w).2++z.2))
    simp only [h,cuts_add]

theorem reserve_mul (ns : List ℕ) (a : ℝ) (F : (ℝ × List ℝ) → ℝ) :
    reservoir ns (fun z => a * F z) = a * reservoir ns F := by
  induction ns generalizing F with
  | nil => rfl
  | cons n ns ih =>
    simp only [reservoir]
    have h (w : List Bool) :=
      ih (fun z => F ((lengths (times n) w).1+z.1,(lengths (times n) w).2++z.2))
    simp only [h,cuts_mul]

theorem reserve_mono (ns : List ℕ) {F G : (ℝ × List ℝ) → ℝ}
    (h : ∀ z, 0 ≤ z.1 → z.1 + z.2.sum = (ns.sum:ℝ) → F z ≤ G z) : reservoir ns F ≤ reservoir ns G := by
  induction ns generalizing F G with
  | nil => exact h (0,[]) le_rfl (by simp)
  | cons n ns ih =>
    rw [reservoir,reservoir]
    apply cuts_mono (times_safe _)
    intro w hw
    apply ih
    intro z hz sum
    refine h _ (add_nonneg (lengths_pos (times_safe _) hw) hz) ?_
    simp only [List.sum_append,List.sum_cons,Nat.cast_add]
    linarith only [sum,(lengths_sum hw).trans (times_total n)]

theorem fair_append (u v : List ℝ) (F : ℝ → ℝ) :
    fair (u++v) F = fair u (fun x => fair v (fun y => F (x+y))) := by
  induction u generalizing F with
  | nil => simp [fair]
  | cons w u ih =>
    rw [List.cons_append,fair,fair,ih,ih]
    simp only [add_assoc]

theorem fair_exchange (u : List ℝ) (ns : List ℕ) (F : ℝ → (ℝ × List ℝ) → ℝ) :
    fair u (fun x => reservoir ns (F x)) =
      reservoir ns (fun z => fair u (fun x => F x z)) := by
  induction u generalizing F with
  | nil => rfl
  | cons w u ih =>
    simp only [fair,ih F,ih (fun x => F (w+x)),show ∀ x:ℝ, x/2=(2:ℝ)⁻¹*x by intro;ring,
      reserve_mul,reserve_add]

theorem multi_eq (ns : List ℕ) (F : ℝ → ℝ) :
    multi ns F = reservoir ns (fun z => fair z.2 F) := by
  induction ns generalizing F with
  | nil => rfl
  | cons n ns ih =>
    rw [multi,occupy_eq,reservoir]
    simp only [toss,Bool.false_eq_true,ite_false,zero_add,ih,fair_append]
    congr 1
    funext w
    exact fair_exchange (lengths (times n) w).2 ns (fun x z => fair z.2 (fun v => F (x+v)))

theorem multi_const (ns : List ℕ) (a : ℝ) : multi ns (fun _ => a) = a := by
  simp only [multi_eq,fair_const,reserve_const]

theorem multi_mono (ns : List ℕ) {F G : ℝ → ℝ} (h : ∀ x, F x ≤ G x) :
    multi ns F ≤ multi ns G := by
  rw [multi_eq,multi_eq]
  exact reserve_mono ns (fun z _ _ => fair_mono z.2 h)

end ThinMatmul.Border.Occupancy
end
