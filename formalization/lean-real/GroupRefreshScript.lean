import BorderPairLaw

/-! Assemble the paired step schedules backwards from their final box.
Each group retains its own concrete local realization. -/
set_option autoImplicit false
set_option maxHeartbeats 940000
noncomputable section
namespace ThinMatmul.Border.Paired
universe u
variable {r n : ℕ} {gs : Chunks}

inductive Planned (r : ℕ) : Chunks → Box → Box → Prop
  | nil (v : Box) : Planned r [] v v
  | cons {a : Tail.Jobs} {J : ℕ} {t : Dyad.Track (Tail.moves a).length}
      {u v : Box} {gs : Chunks} (unit : UnitLaw r J a t)
      (last : t.v (Tail.moves a).length = u) (tail : Planned r gs u v) :
      Planned r ((a,J)::gs) (t.v 0) v

theorem Groups.plan {a b : ℕ} (p : Groups r a b gs) (v : Box)
    (pos : ∀ i, 0<v i) (endp : Global.RightSize v a) :
    ∃ u, (∀ i, 0<u i) ∧ Global.RightSize u b ∧ Planned r gs u v := by
  induction p with
  | nil => exact ⟨v,pos,endp,.nil v⟩
  | @cons b c J l jobs gs part times cap cost _ ih =>
    obtain ⟨u,up,fit,tail⟩ := ih
    obtain ⟨t,start,finish,link⟩ := Global.script part times cap up fit
    have good : ∀ x∈jobs, 0<x.1 ∧ 2*x.1≤1 := by
      intro x hx
      have e : x.1 ∈ jobs.map Prod.fst := List.mem_map.mpr ⟨x,hx,rfl⟩
      rw [times] at e
      obtain ⟨q,hq,h⟩ := List.mem_map.mp e
      rw [← h]
      have bounds := Dyadic.frac_spec (K:=ℝ) (part.valid q hq)
      exact ⟨bounds.1,bounds.2.1⟩
    exact ⟨_,t.pos 0 (Nat.zero_le _),start,.cons ⟨link,good,cost⟩ finish tail⟩

theorem rootCost (K : Type u) [Field K] {v : Box} {n : ℕ}
    (pos : ∀ i, 0<v i) (fit : Global.RightSize v (2^n)) :
    Ranked (2^n) (physical K v 0) := by
  have h : Ranked (v 2+(v 1-1)) (physical K v 0) := physical_rank K v 0
  rw [show v 2+(v 1-1)=2^n by have := pos 1;unfold Global.RightSize at fit;omega] at h
  exact h

theorem rootExtent {v : Box} (fit : Global.RightSize v (2^n)) (i : Fin 3) :
    extent v i = 2^n := by
  unfold extent
  unfold Global.RightSize at fit
  split <;> omega

end ThinMatmul.Border.Paired
