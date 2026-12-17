import GrowRun
/-! Interpolation consumes batches of identical copies. The surviving
matrix tensors can start new, individually chosen interpolations. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
noncomputable section
namespace ThinMatmul.Border.Grow
open Paired
universe u
open Fine (lg pow size prod pos mono)
open Real
open scoped Classical
variable {K : Type u} [Field K] {ι : Type} {F H B I t n r q d J m p k : ℕ}
    {τ ε α ρ D R : ℝ} {V W : Box}
    {L U : Gains} {a : Tail.Jobs} {g : Chunks}
variable {δ x y b E G Z ν c A : ℝ} {M P : ℕ}
variable {ℓ j s i w : ℕ} {C : ℝ}

abbrev pool (K : Type u) [Field K] (V : Box) (J : ℕ) := (matrix K V).prod (diag K J)

theorem issue {T : Tensor K} (root : Ranked n T) (fit : n*I ≤ J) :
    Deg (pool K V J) (source T V I) := by
  have cut := (diag_prod K n I).mono fit
  have step := (Deg.refl (matrix K V)).prod (cut.trans (root.keep (diag K I)))
  exact step.trans ((Deg.unassoc ..).trans
    (((Deg.swap ..).trans (combine ..)).keep _))

theorem launch (K : Type u) [Field K] (s : Setup n F H B r I q τ ε L U a g)
    (time : g.length ≤ q) (sz : Sizes V L U) (fit : 2^n*I ≤ J) :
    ∃ (ι : Type) (Y : Law ι) (P : ι → Tensor K) (y : ι → Fin 3),
      Deg (pool K V J) (Y.U.full P) ∧
      Y.Sound F g.length ((I:ℝ)*2^n*V 1*V 2) I τ ε ∧
      (∀ i ∈ Y.U.keys, AtOne (P i)) ∧
      (∀ i ∈ Y.U.keys, Y.p i = (Y.U.dots i 1:ℝ)*Y.U.dots i 2) ∧
      (evolve (Model.begin 0) (Tail.moves a)).Follows F g.length ε V Y y := by
  have one : Global.RightSize (repeated 1) 1 := ⟨rfl,rfl⟩
  obtain ⟨v,p,h,plan⟩ := s.groups.plan _ (fun _ => Nat.one_pos) one
  have root : Ranked (2^n) ((physical K v 0).prod (diag K 1)) := by
    simpa using (rootCost K p h).prod (show Ranked 1 (diag K 1) from Deg.refl _)
  let cost := Group.unitCost 1 (2^n) V
  let X := Law.start V I cost
  let A := (I:ℝ)*2^n*V 1*V 2
  have run : GrowRun F τ ε V (pool K V J) ((I:ℝ)*cost) I 0 (Model.begin 0) X (fun _ => 0)
      (fun _ => (physical K v 0).prod (diag K 1)) :=
    ⟨s.fine,s.tau,s.positive,by unfold cost Group.unitCost;positivity,
      (issue root fit).trans (Deg.extend _), Law.initial ..,Model.first _ _ _ _ _ (fun i => (sz i).1)⟩
  rw [show (I:ℝ)*cost=A by unfold A cost Group.unitCost;push_cast;ring] at run
  have frame : GrowFrame F H B I 0 (pool K V J) τ ε A 1 V v (diag K 1) g (Model.begin 0) X
      (fun _ => 0) := ⟨run,fun _ _ => by rw [rootExtent h];rfl,fun _ _ => s.start sz time⟩
  obtain ⟨ι,Y,y,out⟩ := fold plan s (fun _ h => h) frame (by omega) zero_le_one
  rw [zero_add] at out
  have follows := out.run.follows
  rw [s.moves] at follows
  refine ⟨ι,Y,_,y,out.run.ranked,out.run.sound,fun i _ => terminal_one K (y i),?_,follows⟩
  intro i hi
  have e : extent (fun _ => 1) (y i) = 1 := by unfold extent; split <;> decide
  rw [out.price i hi,e]
  simp [Group.unitCost]

end ThinMatmul.Border.Grow
