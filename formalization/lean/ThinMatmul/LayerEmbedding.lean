import ThinMatmul.LayerWire

/-!
# Local tensor coordinates in a common slot space

A layout is an injection with a partial inverse. The embedding preserves
every grade on occupied positions. Elsewhere the grade is zero and the
lifted step is the identity. A wiring step can load the local space and
clear all unused positions, or read out any selection of positions.
-/
namespace ThinMatmul.Layer
open Lean.Grind
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [CommRing A] [LE A]
variable {S I J T : Type} {P : Nat}

namespace Wire

def compose (w : Wire K I J) (u : Wire K S I) : Wire K S J :=
  fun j => do
    let a ← w j
    let b ← u a.1
    some (b.1,a.2*b.2)

theorem eval_compose (w : Wire K I J) (u : Wire K S I) (v : S → K) :
    eval (compose w u) v = eval w (eval u v) := by
  funext j
  cases h : w j with
  | none => simp [eval,compose,h]
  | some a =>
    cases g : u a.1 <;> simp [eval,compose,h,g,Semiring.mul_zero,Semiring.mul_assoc]

end Wire

structure Layout (I S : Type) where
  put : I → S
  get : S → Option I
  read : ∀ i, get (put i) = some i
  inv : ∀ s i, get s = some i → put i = s

namespace Layout

def identity : Layout I I := ⟨id,some,fun _ => rfl,fun _ _ h => (Option.some.inj h).symm⟩

variable (p : Layout I S)

def inject (w : Wire K S I) : Wire K S S := fun s => (p.get s).bind w

def extract (w : Wire K I T) : Wire K S T :=
  fun t => (w t).map fun a => (p.put a.1,a.2)

theorem eval_inject (w : Wire K S I) (v : S → K) :
    Wire.eval (p.inject w) v ∘ p.put = Wire.eval w v := by
  funext i
  simp [Wire.eval,inject,p.read]

theorem eval_extract (w : Wire K I T) (v : S → K) :
    Wire.eval (p.extract w) v = Wire.eval w (v ∘ p.put) := by
  funext t
  cases h : w t <;> simp [Wire.eval,extract,h]

def step (f : Step K I P) : Step K S P := fun s =>
  match p.get s with
  | some i => (f i).map p.put
  | none => Row.single s 1

def grade (b : Block K I A P) : S → A := fun s =>
  match p.get s with
  | some i => b.grade i
  | none => 0

omit [CommRing K] in
theorem grade_put (b : Block K I A P) (i : I) : p.grade b (p.put i) = b.grade i := by
  simp [grade,p.read]

def lift (b : Block K I A P) : Block K S A P where
  steps := b.steps.map p.step
  rows := b.rows.map p.put
  digits := b.digits
  grade := p.grade b
  law := by simp only [List.map_map,Function.comp_def,p.grade_put,b.law]
  outside s miss := by
    cases h : p.get s with
    | none => simp [grade,h]
    | some i =>
      have hm : i ∉ b.rows := fun hi => miss (List.mem_map.mpr ⟨i,hi,p.inv _ _ h⟩)
      rw [← p.inv _ _ h,p.grade_put,b.outside _ hm]
  main g hg s := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    cases h : p.get s with
    | none => simp [step,h,Row.single]
    | some i =>
      rw [← p.inv _ _ h]
      simp only [step,p.read,Row.map,p.grade_put,b.main f hf]
  rising g hg s a ha := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    cases h : p.get s with
    | none => simp [step,h,Row.single] at ha
    | some i =>
      simp only [step,h,Row.map] at ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
      rw [← p.inv _ _ h]
      simp only [p.grade_put,b.rising f hf i y hy]

theorem run_steps (l : List (Step K I P)) (v : S → K) :
    run (l.map p.step) v ∘ p.put = run l (v ∘ p.put) := by
  induction l generalizing v with
  | nil => rfl
  | cons f l ih =>
    change run (l.map p.step) (applyStep (p.step f) v) ∘ p.put =
      run l (applyStep f (v ∘ p.put))
    rw [ih]
    apply congrArg (run l)
    funext i
    simp only [Function.comp_apply, applyStep, step, p.read, Row.eval_map]

theorem run_program (l : Program K I A P) (v : S → K) :
    Program.run (l.map p.lift) v ∘ p.put = Program.run l (v ∘ p.put) := by
  unfold Program.run Program.steps
  rw [List.flatMap_map]
  change run (l.flatMap fun b => b.steps.map p.step) v ∘ p.put = _
  rw [← List.map_flatMap]
  exact p.run_steps _ v

theorem depth (l : Program K I A P) :
    (Program.steps (l.map p.lift)).length = (Program.steps l).length := by
  simp [Program.steps,List.length_flatMap,Function.comp_def,lift]

end Layout
end ThinMatmul.Layer
