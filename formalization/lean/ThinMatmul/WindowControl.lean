import ThinMatmul.WindowPast
import ThinMatmul.ReaderPolicyLayout

/-!
# Compiling an adaptive sequence from its selection rule

For each possible split we need the decision made at a word of
labels. A selection cannot see the digits of its own batch or a
later one. All chart, tensor factorization and sparsity witnesses
are constructed from this single causality condition.
-/
namespace ThinMatmul.BlockVariance.Reader
open Lean.Grind WindowShear SpareCopies
universe u
variable {K : Type u} [CommRing K] {N : Nat} {l : List (Reader K N)}

structure Event (l : List (Reader K N)) where
  root : Reader K N
  atRoot : Cursor root l
  digit : Fin root.m

local instance (a : Reader K N) : DecidableEq (Sigma (Window.Point a.shape)) := a.eq

structure Control (l : List (Reader K N)) where
  clock : ReaderPolicy.Layout l
  select : ∀ e : Event l, Word l → Split e.root
  on_digit : ∀ e q, (select e q).k = e.digit
  stable : ∀ e f : Event l, clock.time f.atRoot f.digit ≤ clock.time e.atRoot e.digit →
    ∀ q x, e.atRoot.Agrees e.digit q x → select f (e.atRoot.replace q x) = select f q

namespace Control
variable (c : Control l)

def time (e : Event l) := c.clock.time e.atRoot e.digit
def action (e : Event l) := e.atRoot.action (c.select e)
def diag (e : Event l) := (c.action e).diag

def frame (e : Event l) (q : Word l) :=
  e.atRoot.chart e.digit q (c.select e q) (c.on_digit e q)

def past (e : Event l) (q : Word l) :
    (h : List (Event l)) → (∀ f ∈ h, c.time f ≤ c.time e) →
      (c.frame e q).Factors (h.map c.diag)
  | [], _ => .nil
  | f::h, early => .cons
      (e.atRoot.factor e.digit q (c.select e q) (c.on_digit e q) f.atRoot (c.select f)
        (fun _ => c.stable e f (early f List.mem_cons_self) q))
      (past e q h fun g hg => early g (List.mem_cons_of_mem _ hg))

def view (e : Event l) (h : List (Event l)) (early : ∀ f ∈ h, c.time f ≤ c.time e)
    (s : Space l) :
    Window.View (N^192) (N^5) (Edge l) (h.map c.diag) (c.action e) s :=
  let q := coordLabels (roots l) s
  let z : Fiber l q := ⟨s,rfl⟩
  ⟨c.frame e q,e.atRoot.hereAt e.digit q z,z,e.atRoot.located e.digit q z,
    e.atRoot.model e.digit q (c.select e) (c.on_digit e q)
      (c.stable e e (Nat.le_refl _) q),c.past e q h early,
    e.atRoot.edge e.digit q (c.select e q) (c.on_digit e q) z⟩

def Ordered (w : List (Event l)) := w.Pairwise (fun a b => c.time a ≤ c.time b)

def sequence : (h w : List (Event l)) →
    (∀ a ∈ h, ∀ b ∈ w, c.time a ≤ c.time b) → c.Ordered w →
    Window.Sequence (N^192) (N^5) (Edge l) (h.map c.diag) (w.map c.action)
  | _, [], _, _ => .nil
  | h, e::es, early, order => by
    refine .cons (c.view e h fun f hf => early f hf _ List.mem_cons_self) ?_
    have stable : ∀ a ∈ h ++ [e], ∀ b ∈ es, c.time a ≤ c.time b := by
      intro a ha b hb
      rcases List.mem_append.mp ha with ha | ha
      · exact early a ha b (List.mem_cons_of_mem _ hb)
      · obtain rfl := List.mem_singleton.mp ha
        exact (List.pairwise_cons.mp order).1 _ hb
    have tail := sequence (h ++ [e]) es stable (List.pairwise_cons.mp order).2
    rw [List.map_append] at tail
    exact tail

def stage (w : List (Event l)) (order : c.Ordered w) : Stage l where
  actions := w.map c.action
  views := c.sequence [] w (by simp) order
  matrices := w.map fun e => e.atRoot.matrices (c.select e)
  diag := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left (fun e _ => e.atRoot.diagonal (c.select e))

theorem original (w : List (Event l)) (order : c.Ordered w) :
    Window.compose ((c.stage w order).actions.map Window.Action.full) =
      Window.compose (w.map fun e => (c.action e).full) := by
  simp only [stage,List.map_map,Function.comp_def]

end Control
end ThinMatmul.BlockVariance.Reader
