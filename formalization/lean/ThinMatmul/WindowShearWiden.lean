import ThinMatmul.WindowShearLabels

/-!
# A common fan-in bound

Use a common bound for a sequence of blocks without inserting any
operations or changing any scheduled edge.
-/
namespace ThinMatmul.WindowShear
open Lean.Grind
open ThinMatmul.Layer (Row Step Program)
universe u v w
variable {K : Type u} {S : Type} {X : Type w} {P Q : Nat}
    {A : Type v} [CommRing A] [LE A] (b : P ≤ Q)

def widenRow (r : Row K S P) : Row K S Q :=
  ⟨r.main,r.extra,Nat.le_trans r.fit b⟩

def widenStep (f : Step K S P) : Step K S Q := fun s => widenRow b (f s)

def widenSteps (fs : List (Step K S P)) := fs.map (widenStep b)

@[simp] theorem widenRow_main (r : Row K S P) : (widenRow b r).main = r.main := rfl

@[simp] theorem widenRow_extra (r : Row K S P) : (widenRow b r).extra = r.extra := rfl

@[simp] theorem widenStep_main (f : Step K S P) (s : S) :
    (widenStep b f s).main = (f s).main := rfl

@[simp] theorem widenStep_extra (f : Step K S P) (s : S) :
    (widenStep b f s).extra = (f s).extra := rfl

@[simp] theorem widenSteps_length (fs : List (Step K S P)) :
    (widenSteps b fs).length = fs.length := List.length_map _

theorem widenSteps_mem {fs : List (Step K S P)} {g : Step K S Q} (h : g ∈ widenSteps b fs) :
    ∃ f ∈ fs, g = widenStep b f := by
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
  exact ⟨f,hf,rfl⟩

theorem widenSteps_fixed {key : S → X} {fs : List (Step K S P)}
    (fixed : ∀ f ∈ fs, Fixed key f) :
    ∀ g ∈ widenSteps b fs, Fixed key g := by
  intro g hg
  obtain ⟨f,hf,rfl⟩ := widenSteps_mem b hg
  exact fixed f hf

@[simp] theorem widenRow_eval [CommRing K] (r : Row K S P) (v : S → K) :
    (widenRow b r).eval v = r.eval v := rfl

@[simp] theorem widenStep_apply [CommRing K] (f : Step K S P) :
    Layer.applyStep (widenStep b f) = Layer.applyStep f := rfl

@[simp] theorem widenSteps_run [CommRing K] (fs : List (Step K S P)) :
    Layer.run (widenSteps b fs) = Layer.run fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    funext v
    exact congrFun ih (Layer.applyStep f v)

def widenBlock (bl : Layer.Block K S A P) : Layer.Block K S A Q where
  steps := widenSteps b bl.steps
  rows := bl.rows
  grade := bl.grade
  digits := bl.digits
  law := bl.law
  outside := bl.outside
  main g hg := by
    obtain ⟨f,hf,rfl⟩ := widenSteps_mem b hg
    exact bl.main f hf
  rising g hg := by
    obtain ⟨f,hf,rfl⟩ := widenSteps_mem b hg
    exact bl.rising f hf

def widenProgram (l : Program K S A P) : Program K S A Q := l.map (widenBlock b)

@[simp] theorem widenBlock_run [CommRing K] (bl : Layer.Block K S A P) :
    (widenBlock b bl).run = bl.run := widenSteps_run b bl.steps

@[simp] theorem widenBlock_length (bl : Layer.Block K S A P) :
    (widenBlock b bl).steps.length = bl.steps.length := widenSteps_length b _

@[simp] theorem widenProgram_length (l : Program K S A P) :
    (widenProgram b l).length = l.length := List.length_map _

theorem widenProgram_steps (l : Program K S A P) :
    Program.steps (widenProgram b l) = widenSteps b (Program.steps l) := by
  simp only [Program.steps,widenProgram,widenSteps,List.flatMap_map,List.map_flatMap]
  rfl

@[simp] theorem widenProgram_depth (l : Program K S A P) :
    (Program.steps (widenProgram b l)).length = (Program.steps l).length := by
  rw [widenProgram_steps,widenSteps_length]

@[simp] theorem widenProgram_run [CommRing K] (l : Program K S A P) :
    Program.run (widenProgram b l) = Program.run l := by
  rw [Program.run,Program.run,widenProgram_steps,widenSteps_run]

theorem widenProgram_fixed {key : S → X} {l : Program K S A P}
    (fixed : ∀ f ∈ Program.steps l, Fixed key f) :
    ∀ g ∈ Program.steps (widenProgram b l), Fixed key g := by
  rw [widenProgram_steps]
  exact widenSteps_fixed b fixed

theorem widenProgram_mem {l : Program K S A P} {z : Layer.Block K S A Q}
    (h : z ∈ widenProgram b l) : ∃ w ∈ l, z = widenBlock b w := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
  exact ⟨w,hw,rfl⟩

end ThinMatmul.WindowShear
