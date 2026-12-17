import StartShear

/-! The eight blocks compute exactly the sparse steps of the real
program. Every interval and grade agrees after rational inclusion. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6200
set_option cleanup.letToHave false
namespace ThinMatmul.IntegralAlgebra.Initial.Replay
open Population (ell)
open SmoothOrders (needed lengthAt Reserved reservation)
open SingleRun.Spare (reserved)
open SpareCopies Layer IntegralLayers WindowPower GradedMoments
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n d t p H P : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m W)

open PackedFourier.X (bundle)
universe u
variable {F : Type u} [Lean.Grind.CommRing F]

open RationalStop (real lift)
variable {S : Type} {l : List (SpareCopies.Factor F)}

variable {x : Program F S ℝ P} {y : Program F S ℚ P}

omit [Lean.Grind.CommRing F] in
theorem steps_eq (a : List.Forall₂ Same x y) : Program.steps x = Program.steps y := by
  induction a with
  | nil => rfl
  | cons h _ ih => unfold Program.steps at ih ⊢; simp only [List.flatMap_cons,h.step,ih]

def intervalsAt {A : Type} [Lean.Grind.CommRing A] [LE A] {u : ℕ}
    (g : Program F S A P) (start : ℕ) (ht : 0 < u) : List (Band S A) :=
  (Program.pieces g start).map fun z =>
    ⟨z.1,z.1+z.2.steps.length,u,ht,z.2.grade,fun _ => true⟩

omit [Lean.Grind.CommRing F] in
theorem bands_eq {u : ℕ} (ht : 0 < u) (a : List.Forall₂ Same x y) (start : ℕ) :
    intervalsAt x start ht = (intervalsAt y start ht).map real := by
  induction a generalizing start with
  | nil => rfl
  | @cons i j xs ys h _ ih =>
    have step := ih (start+j.steps.length)
    unfold intervalsAt at step ⊢
    simp only [Program.pieces,List.map_cons,h.step,h.grade,step]
    rfl

def matching (h p : ℕ) (r : F) (u : Decisions l) (small : ∀ a ∈ l, a.rows.size ≤ P) :
    Program F (cells (h+1) l) ℚ P :=
  [Wire.block fieldBias (Wire.swaps h p l),
   (run h p r true u small).toBlock,
   (run h p r false u small).toBlock,
   (run h p r true u small).toBlock]

theorem matching_eq (h p : ℕ) (r : F) (u : Decisions l) (s : Support l P) :
    List.Forall₂ Same (matchingBlocks fieldBias h r l s p) (matching h p r u s.size) :=
  .cons (wire _) (.cons (run_eq h p r true u s)
    (.cons (run_eq h p r false u s) (.cons (run_eq h p r true u s) .nil)))

def eight (h : ℕ) (r : F) (u : Decisions l) (small : ∀ a ∈ l, a.rows.size ≤ P) :=
  matching h 0 r u small ++ matching h 1 r u small

omit [Lean.Grind.CommRing F] in
theorem joinPairs {a : Program F S ℝ P} {b : Program F S ℚ P}
    (h : List.Forall₂ Same x y) (g : List.Forall₂ Same a b) :
    List.Forall₂ Same (x++a) (y++b) := by
  induction h with
  | nil => exact g
  | cons e _ ih => exact .cons e ih

theorem eight_eq (h : ℕ) (r : F) (u : Decisions l) (s : Support l P) :
    List.Forall₂ Same (Layer.blocks fieldBias h r l s) (eight h r u s.size) :=
  joinPairs (matching_eq h 0 r u s) (matching_eq h 1 r u s)

end ThinMatmul.IntegralAlgebra.Initial.Replay
