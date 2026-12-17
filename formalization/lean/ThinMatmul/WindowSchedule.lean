import ThinMatmul.WindowCalendar
import ThinMatmul.WindowBlockExecution

/-!
# Executing consecutive windows

A nondecreasing assignment of batch numbers to windows can leave
windows empty. The parent acts last, so the list of windows is
reversed exactly once. The product within each window keeps its
parent-to-child order.
-/
namespace ThinMatmul.BlockVariance.Reader.Control
open Lean.Grind WindowShear SpareCopies
universe u v
variable {K : Type u} [CommRing K] {N : Nat} {l : List (Reader K N)}
    (c : Control l)

structure Cuts (c : Control l) where
  count : Nat
  window : Nat → Nat
  mono : ∀ a b, a ≤ b → window a ≤ window b
  fit : ∀ e, window (c.time e) < count

namespace Cuts
variable {c} (r : Cuts c)

def number (e : Event l) := r.window (c.time e)
def piece (j : Nat) : {w : List (Event l) // c.Ordered w} :=
  ⟨c.calendar.filter (fun e => decide (r.number e = j)), List.Pairwise.filter _ c.ordered⟩
def pieces := (List.range r.count).map r.piece

private theorem step (j : Nat) (w : List (Event l)) (h : c.Ordered w) :
    w.filter (fun e => decide (r.number e < j+1)) =
      w.filter (fun e => decide (r.number e < j)) ++
      w.filter (fun e => decide (r.number e = j)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨early,ord⟩ := List.pairwise_cons.mp h
    by_cases h1 : r.number a < j
    · simp [h1,Nat.ne_of_lt h1,Nat.lt_succ_of_lt h1,ih ord]
    have empty : w.filter (fun e => decide (r.number e < j)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro b hb
      have le : r.number a ≤ r.number b := r.mono _ _ (early b hb)
      simp only [decide_eq_true_eq]; omega
    by_cases eq : r.number a = j
    · simp [eq,ih ord,empty]
    · simp [h1,eq,show ¬r.number a < j+1 by omega,ih ord]

theorem join : (r.pieces.map Subtype.val).flatten = c.calendar := by
  have eq (n : Nat) :
      (((List.range n).map r.piece).map Subtype.val).flatten =
      c.calendar.filter (fun e => decide (r.number e < n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.map_append,List.flatten_append,
        ih,r.step _ _ c.ordered]
      simp [piece]
  exact (eq _).trans (List.filter_eq_self.mpr fun e _ => decide_eq_true (r.fit e))

def build (w : {w : List (Event l) // c.Ordered w}) := c.stage w.val w.property
def stages := (r.pieces.map (build (c := c))).reverse

theorem count_eq : r.stages.length = r.count := by simp [stages,pieces]

theorem total : (r.stages.map (fun w => w.actions.length)).sum = (moves l).length := by
  rw [← c.size,← r.join,List.length_flatten]
  simp [stages,build,stage,List.map_reverse,List.sum_reverse,Function.comp_def]

end Cuts

private theorem compose_append (a b : List (Op K (Space l))) :
    Window.compose (a ++ b) = Window.compose a ∘ Window.compose b := by
  induction a with
  | nil => rfl
  | cons f a ih => rw [List.cons_append,Window.compose,ih]; rfl

private theorem original_append (a b : List (Stage l)) :
    Stage.original (a ++ b) = Stage.original b ∘ Stage.original a := by
  induction a with
  | nil => rfl
  | cons f a ih => rw [List.cons_append,Stage.original,ih]; rfl

def product (es : List (Event l)) := Window.compose (es.map fun e => (c.action e).full)

private theorem on_pieces (ps : List {w : List (Event l) // c.Ordered w}) :
    Stage.original (ps.map (Cuts.build (c := c))).reverse =
      c.product (ps.map Subtype.val).flatten := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    rw [List.map_cons,List.reverse_cons,original_append,ih,List.map_cons,List.flatten_cons,
      product,product,List.map_append,compose_append,Stage.original,Cuts.build,c.original]
    rfl

theorem Cuts.correct {c : Control l} (r : Cuts c) :
    Stage.original r.stages = c.product c.calendar := by
  rw [Cuts.stages,c.on_pieces,r.join]

end ThinMatmul.BlockVariance.Reader.Control
