import OcMultiLaw

/-! The total initial delay is bounded in expectation by twice
the number of roots. A single large root anywhere in the list
suffices to control the number of heavy noninitial runs. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ThinMatmul.Border.Occupancy
open Tail.Toss (times)

theorem reserve_lead (ns : List ℕ) :
    reservoir ns (fun z => z.1) ≤ 2*(ns.length:ℝ) := by
  induction ns with
  | nil => simp [reservoir]
  | cons n ns ih =>
    obtain ⟨bs,_,e,h⟩ := unit_blocks n
    have p := lead_exp h
    rw [e] at p
    simp only [reservoir,reserve_add,reserve_const,cuts_add,cuts_const,
      List.length_cons,Nat.cast_succ]
    linarith

theorem heavy_append (x y : List ℝ) : heavy (x++y) = heavy x + heavy y := by
  simp [heavy]

theorem reserve_loss {n : ℕ} {ns : List ℕ} (mem : n ∈ ns) :
    reservoir ns (fun z => loss (center n - heavy z.2)) ≤ n := by
  induction ns with
  | nil => simp at mem
  | cons m ns ih =>
    rw [reservoir]
    rcases List.mem_cons.mp mem with e|later
    · subst m
      obtain ⟨bs,sz,eq,h⟩ := unit_blocks n
      have t := shortfall_zero bs h
      rw [sz,eq] at t
      refine le_trans (cuts_mono (times_safe _) ?_) t
      intro w _
      refine le_trans (reserve_mono ns ?_)
        (reserve_const ns (loss (center n - heavy (lengths (times n) w).2))).le
      intro z _ _
      apply loss_mono
      simp only [heavy_append,Nat.cast_add]
      linarith [Nat.cast_nonneg (α:=ℝ) (heavy z.2)]
    · refine le_trans (cuts_mono (times_safe _) ?_) (cuts_const (times m) (n:ℝ)).le
      intro w _
      refine le_trans (reserve_mono ns ?_) (ih later)
      intro z _ _
      apply loss_mono
      simp only [heavy_append,Nat.cast_add]
      linarith [Nat.cast_nonneg (α:=ℝ) (heavy (lengths (times m) w).2)]

theorem multi_add (ns : List ℕ) (F G : ℝ → ℝ) :
    multi ns (fun x => F x + G x) = multi ns F + multi ns G := by
  simp only [multi_eq,fair_add,reserve_add]

theorem occupy_mono {ts : List ℝ} (ok : safe ts) (b : Bool)
    {F G : ℝ → ℝ} (h : ∀ x, F x ≤ G x) : occupy ts b F ≤ occupy ts b G := by
  rw [occupy_eq,occupy_eq]
  exact cuts_mono ok fun _ _ => fair_mono _ fun _ => h _

theorem occupy_const (ts : List ℝ) (b : Bool) (c : ℝ) :
    occupy ts b (fun _ => c) = c := by simp only [occupy_eq,toss,fair_const,cuts_const]

theorem occupy_add (ts : List ℝ) (b : Bool) (F G : ℝ → ℝ) :
    occupy ts b (fun x => F x + G x) = occupy ts b F + occupy ts b G := by
  simp only [occupy_eq,toss,fair_add,cuts_add]

end ThinMatmul.Border.Occupancy
end
