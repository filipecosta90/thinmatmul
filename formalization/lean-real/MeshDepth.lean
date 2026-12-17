import MeshRoom

/-! A crude upper bound on every address touched by an active
direct split. It uses only the input lengths, the unit step counts
and the jobs in a path. Empty splits have no local digits. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5400
namespace ThinMatmul.Aspect.Mesh.RouteSize
open Scale PackedBranch
open MultiState (Shape Split)
open Population (ell)
variable {s N a b c n : ℕ} {F G : Shapes s} {j : Job}
def Fits (N : ℕ) (F : Shapes s) := ∀ i, (F i).need ≤ N

theorem Fits.mono (h : Fits a F) (l : a ≤ b) : Fits b F := fun i => (h i).trans l

theorem join (π : Split s a b) (X : Shapes a) (Y : Shapes b) :
    Fits N (π.join X Y) ↔ Fits N X ∧ Fits N Y := by
  unfold Fits
  rw [π.all]
  simp only [Split.join,π.at_pos,Sum.elim_inl,Sum.elim_inr]

theorem turn (x : Shape) : x.turn.need = x.need := by
  cases x with | mk _ _ _ t => cases t <;> rfl
theorem reflect (x : Shape) : x.reflect.need = x.need := by
  cases x with | mk _ _ _ t => cases t <;> simp [Shape.reflect,Shape.need,Nat.add_comm]
theorem oriented (w : PackedHistory.Batch) (sw : Bool) (F : Shapes s) :
    Fits N (global w sw F) ↔ Fits N F := by
  unfold global orient rotate
  split <;> try split
  all_goals cases sw <;> simp [Fits,MultiState.Config.turn,MultiState.Config.reflect,turn,reflect]

def Live (N : ℕ) (j : Job) :=
  0 < j.batch.s → j.a+j.b+j.r ≤ N ∧ j.a+j.c ≤ N

theorem head (l : Layout s j) (h : Fits N l.start) (f : j.p+1 ≤ c) :
    Live (c*N) j ∧ ∀ labels, Fits (c*N) (l.axes (MultiState.child j.a j.b j.c labels)) := by
  rw [Layout.start,Layout.axes,oriented,join] at h
  have l₁ : N ≤ c*N := Nat.le_mul_of_pos_left _ (by omega)
  have u (i : Fin j.batch.s) : j.a+j.b+j.r ≤ N := by
    have g := h.1 i
    simp [MultiState.parent,MultiState.Block.active,Shape.need] at g
    omega
  have v (i : Fin j.batch.s) : j.a+j.c ≤ c*N :=
    (show j.a+j.c ≤ (j.p+1)*j.r by rw [j.size];omega).trans
      (Nat.mul_le_mul f (by have := u i;omega))
  refine ⟨fun p => ⟨(u ⟨0,p⟩).trans l₁,v ⟨0,p⟩⟩,?_⟩
  intro labels
  rw [Layout.axes,oriented,join]
  refine ⟨fun i => ?_,h.2.mono l₁⟩
  have z := (u i).trans l₁
  have y := v i
  by_cases e : labels i = 3 <;>
    simp [MultiState.child,MultiState.Block.active,Interpolate.sourceLength,
      Interpolate.targetLength,Shape.need,e] <;> omega

theorem plan {jobs : List Job} (p : Plan s jobs F G) (hc : 0<c)
    (cap : ∀ j ∈ jobs, j.p+1 ≤ c) (start : Fits N F) :
    Fits (c^jobs.length*N) G ∧ ∀ j ∈ jobs, Live (c^jobs.length*N) j := by
  induction p generalizing N with
  | done π perm eq =>
    simp only [List.length_nil,pow_zero,one_mul]
    refine ⟨fun i => ?_,by simp⟩
    obtain ⟨j,rfl⟩ := PackedBranch.onto perm i
    rw [eq] at start
    exact start j
  | @fork j l G a tail ih =>
    obtain ⟨e,v⟩ := head a start (cap j List.mem_cons_self)
    let h : PackedHistory.Rank j.batch := ⟨0,PackedHistory.bin_pos j.batch.fit⟩
    have eq := ih h (fun i hi => cap i (List.mem_cons_of_mem _ hi)) (v (a.active.labels h))
    rw [List.length_cons,pow_succ,Nat.mul_assoc]
    refine ⟨eq.1,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|tail
    · have m : c*N ≤ c^l.length*(c*N) := Nat.le_mul_of_pos_left _ (Nat.pow_pos hc)
      exact fun pos => ⟨(e pos).1.trans m,(e pos).2.trans m⟩
    exact eq.2 u tail
  | @sort j l G a tail ih =>
    obtain ⟨e,v⟩ := head a start (cap j List.mem_cons_self)
    have eq := ih (fun i hi => cap i (List.mem_cons_of_mem _ hi)) (v (prototype j.batch))
    rw [List.length_cons,pow_succ,Nat.mul_assoc]
    refine ⟨eq.1,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|tail
    · have m : c*N ≤ c^l.length*(c*N) := Nat.le_mul_of_pos_left _ (Nat.pow_pos hc)
      exact fun pos => ⟨(e pos).1.trans m,(e pos).2.trans m⟩
    exact eq.2 u tail

end ThinMatmul.Aspect.Mesh.RouteSize
