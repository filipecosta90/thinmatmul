import ThinMatmul.WindowReaderProof

/-!
# Multiple roots and adaptive choice of diagonals

A window provides the local charts of its actions, including the
one-root checks on the preceding diagonals. Each action specifies
one matrix choice for each tuple of labels. Products of these choices
are computed by the compiler. The supplied charts can be different
at every row and every time.
-/
namespace ThinMatmul.BlockVariance.Reader
open Lean.Grind Std ThinMatmul.Layer ThinMatmul.GradedMoments
open ThinMatmul.WindowShear ThinMatmul.SpareCopies
open ThinMatmul.Window (Action Sequence)
open ThinMatmul.WindowPower (Tape)
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]
    {N d b k B : Nat} {l : List (Reader K N)}

def Edge (l : List (Reader K N)) (s t : Coords (roots l)) :=
  Changes l (coordLabels (roots l) s) (coordLabels (roots l) t)

structure Stage (l : List (Reader K N)) where
  actions : List (Action K (Coords (roots l)))
  views : Sequence (N^192) (N^5) (Edge l) [] actions
  matrices : List (Labels (roots l) → Matrices (roots l))
  diag : actions.map Action.diag = matrices.map (varyTensor (roots l))

namespace Stage
variable (bias : Bias A) (h : Nat) (hn : 2 ≤ N) (w : Stage l)

def choice := productChoice (roots l) w.matrices

theorem product : Window.compose (w.actions.map Action.diag) = varyTensor (roots l) w.choice := by
  rw [w.diag,compose_varyTensor,choice]

def compile := chunk bias h (roots l) w.choice (centered A l) w.views.program
  (fun f hf s => by rw [(w.views.edges f hf s).1])
  (fun f hf s e he => raises ((w.views.edges f hf s).2 e he)) (Window.Split.fit hn)

theorem copies (v : Vec K (Cells h (roots l))) :
    let f := factors (roots l)
    let x := Wire.eval (Wire.pads h f) v
    let y := Layer.run (w.compile bias h hn).steps x
    (∀ j, readCopy (h+1) f (widen h (SpareCopies.digits f) j) y =
      Window.compose (w.actions.map Action.full) (readCopy h f j v)) ∧
    (∀ j, spare h (SpareCopies.digits f) j → readCopy (h+1) f j y = (fun _ => 0)) := by
  dsimp only
  rw [compile,chunk_run]
  obtain ⟨live,unused⟩ := varyFollowPad bias h (roots l) w.choice w.views.program v
  exact ⟨fun j => (live j).trans (by rw [← w.product]; exact w.views.run _),unused⟩

theorem depth : (w.compile bias h hn).steps.length = 6*l.length + 2 + w.actions.length := by
  rw [compile,chunk_steps,List.length_append,widenSteps_length,vary_depth,lift_length,
    w.views.size]
  rw [show (roots l).length = l.length from List.length_map _]

def program (ws : List (Stage l)) := ws.map (compile bias h hn)

variable (ws : List (Stage l))

theorem eight : ∀ c ∈ program bias h hn ws, c.inside.length = 8 := by
  intro c hc
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc
  erw [compile,chunk,widenProgram_length,vary_length]

theorem length :
    ((program bias h hn ws).flatMap Chunk.steps).length =
      (6*l.length + 2)*ws.length + (ws.map (fun a => a.actions.length)).sum := by
  induction ws with
  | nil => simp [program]
  | cons a ws ih =>
    simp only [program,List.map_cons,List.flatMap_cons,List.length_append,List.length_cons,
      List.sum_cons,depth,Nat.mul_succ] at *
    omega

theorem laws (hk : 0 < k) (bands : List Nat) (short : bands.length ≤ k^2)
    (same : (moves l).Perm (blockMoves d b bands))
    (flat : ∀ x, multiplicity (roots l) x = B) (few : l.length ≤ 2*d) :
    ∀ a ∈ Tape.intervals (program bias h hn ws) (2*k) (by omega),
      Distributed (a.z N) (gap A N d) (slots (h+1) (roots l)).entries := by
  have hn' : 0 < N := by omega
  apply Tape.interval_scores _ _ _ (fun i q =>
    Distributed (fun s => scale A N i * q s) (gap A N d) (slots (h+1) (roots l)).entries)
  · exact slots_distributed l hn' (by omega) (block_variance l bands short same) _ flat
  · intro c hc a ha
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hc
    exact varied_law bias h (roots l) hn' (by simpa [roots] using few) w.choice
      (Window.Split.fit hn) a ha

end Stage
end ThinMatmul.BlockVariance.Reader
