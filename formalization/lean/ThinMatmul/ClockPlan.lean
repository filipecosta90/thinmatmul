import ThinMatmul.PackedBranchDyadic
import ThinMatmul.MultiPairs

/-! A list of jobs with shapes recorded up to root permutations. Each
job can sort the exchanged roots into the canonical output positions.
Inside a block this gives an actual PackedBranch.Plan. -/
namespace ThinMatmul.ClockPlan
open MultiState PackedBranch
variable {s : Nat} {j : Job} {u v jobs : List Job} {A B C D : List Shape}

def Act (j : Job) (A B : List Shape) : Prop :=
  ∀ {s : Nat} (F : Shapes s), (List.ofFn F).Perm A →
    ∃ a : Layout s j, F = a.start ∧ (List.ofFn a.finish).Perm B

inductive Play : List Job → List Shape → List Shape → Prop
  | nil {A B : List Shape} (h : A.Perm B) : Play [] A B
  | step {j : Job} {A B C : List Shape} {jobs : List Job} (h : Act j A B) (t : Play jobs B C) : Play (j::jobs) A C

theorem Act.reorder (h : Act j A B) (p : C.Perm A) (q : D.Perm B) : Act j C D := by
  intro s F e
  obtain ⟨a,eq,f⟩ := h F (e.trans p)
  exact ⟨a,eq,f.trans q.symm⟩

namespace Play

theorem plan (h : Play jobs A B) (F : Shapes s) (p : (List.ofFn F).Perm A) :
    ∃ G : Shapes s, (List.ofFn G).Perm B ∧ Nonempty (Plan s jobs F G) := by
  induction h generalizing F with
  | nil r =>
    exact ⟨F,p.trans r,⟨.done id (by simp [Interpolate.Reorders]) rfl⟩⟩
  | step h _ ih =>
    obtain ⟨a,rfl,r⟩ := h F p
    obtain ⟨G,e,⟨q⟩⟩ := ih a.finish r
    exact ⟨G,e,⟨.sort a q⟩⟩

theorem length (h : Play jobs A B) : A.length = B.length := by
  obtain ⟨_,e,_⟩ := h.plan (s := A.length) A.get (by rw [show List.ofFn A.get = A from list_of_get A rfl])
  simpa using e.length_eq

theorem cut (h : Play (u++v) A B) : ∃ C, Play u A C ∧ Play v C B := by
  induction u generalizing A with
  | nil => exact ⟨A,.nil (List.Perm.refl _),h⟩
  | cons j u ih =>
    cases h with
    | step x t =>
      obtain ⟨C,p,q⟩ := ih t
      exact ⟨C,.step x p,q⟩

theorem reorder (h : Play jobs A B) (p : C.Perm A) (q : D.Perm B) : Play jobs C D := by
  induction h generalizing C with
  | nil r => exact .nil ((p.trans r).trans q.symm)
  | step x _ ih => exact .step (x.reorder p (List.Perm.refl _)) (ih (List.Perm.refl _) q)

theorem append (h : Play u A B) (k : Play v B C) : Play (u++v) A C := by
  induction h with
  | nil r => exact k.reorder r (List.Perm.refl _)
  | step x _ ih => exact .step x (ih k)
end Play

end ThinMatmul.ClockPlan
