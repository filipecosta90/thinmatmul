import ThinMatmul.WindowParts

/-!
# Change of coordinates within one reader window

The list of moves is in chronological order. On input vectors the last
one acts first. The diagonal product is executed before all corrections.
-/
namespace ThinMatmul.Window
open Lean.Grind ThinMatmul.Layer ThinMatmul.SpareCopies
universe u
variable {X : Type} {I : X → Type} {K : Type u} [CommRing K] {P Q : Nat}

namespace Move
variable (m : Move K I Q)

def apply (v : Vec K (Sigma I)) := plus ((onParts m.diag).f v) (m.spill v)

def transformed (F : Diagonal K I) : Op K (Sigma I) :=
  (onParts F).f ∘ m.spill ∘ (onParts (after F m.diag)).g

theorem transformed_linear (F : Diagonal K I) : Linear (m.transformed F) :=
  (onParts F).lf.comp (m.linear.comp (onParts _).lg)

variable [DecidableEq (Sigma I)] (p : Parts I P)

def correction (F : Diagonal K I) : Step K (Sigma I) (Q * P) :=
  fun s => addRow (m.transformed F) s (p.slots (m.near s.1))
    (Nat.le_trans (p.size _) (Nat.mul_le_mul_right P (m.short _)))

theorem conjugate (F : Diagonal K I) (v : Vec K (Sigma I)) :
    applyStep (m.correction p F) ((onParts (after F m.diag)).f v) =
    (onParts F).f (m.apply v) := by
  funext s
  unfold applyStep correction
  rw [read_row _ (m.transformed_linear F) _ _ (restrict p (local_change F _ m.reads) s)]
  simp only [transformed,Function.comp_apply,(onParts _).gf,apply,(onParts F).lf.add]
  rfl

theorem neighbour (F : Diagonal K I) (s : Sigma I) (a : Sigma I × K)
    (h : a ∈ (m.correction p F s).extra) : a.1.1 ∈ m.near s.1 :=
  (p.mem _ _).mp (source _ _ _ _ a h)

end Move

def product : List (Move K I Q) → Op K (Sigma I)
  | [] => id
  | m::ms => m.apply ∘ product ms

def finish : Diagonal K I → List (Move K I Q) → Diagonal K I
  | F, [] => F
  | F, m::ms => finish (after F m.diag) ms

variable [DecidableEq (Sigma I)] (p : Parts I P)

def steps : Diagonal K I → List (Move K I Q) → List (Step K (Sigma I) (Q * P))
  | _, [] => []
  | F, m::ms => steps (after F m.diag) ms ++ [m.correction p F]

theorem length (F : Diagonal K I) (ms : List (Move K I Q)) :
    (steps p F ms).length = ms.length := by
  induction ms generalizing F with
  | nil => rfl
  | cons m ms ih => simp [steps,ih]

theorem telescope (F : Diagonal K I) (ms : List (Move K I Q)) (v : Vec K (Sigma I)) :
    Layer.run (steps p F ms) ((onParts (finish F ms)).f v) =
    (onParts F).f (product ms v) := by
  induction ms generalizing F with
  | nil => rfl
  | cons m ms ih =>
    rw [steps,finish,Layer.run_append,ih]
    exact m.conjugate p F (product ms v)

theorem run (ms : List (Move K I Q)) (v : Vec K (Sigma I)) :
    Layer.run (steps p (unit K I) ms) ((onParts (finish (unit K I) ms)).f v) =
    product ms v := telescope p _ _ _

theorem edges (F : Diagonal K I) (ms : List (Move K I Q))
    (f : Step K (Sigma I) (Q * P)) (hf : f ∈ steps p F ms) :
    ∃ m ∈ ms, ∀ s, (f s).main = (s,1) ∧ ∀ a ∈ (f s).extra, a.1.1 ∈ m.near s.1 := by
  induction ms generalizing F with
  | nil => simp [steps] at hf
  | cons m ms ih =>
    rw [steps,List.mem_append,List.mem_singleton] at hf
    rcases hf with h | rfl
    · obtain ⟨b,hb,d⟩ := ih _ h
      exact ⟨b,List.mem_cons_of_mem _ hb,d⟩
    · exact ⟨m,by simp,fun s => ⟨rfl,m.neighbour p F s⟩⟩

end ThinMatmul.Window
