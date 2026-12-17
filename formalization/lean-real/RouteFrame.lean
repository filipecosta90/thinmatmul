import RouteTree

/-! Indexing a fixed physical dot by its passive addresses and
current active axes, independently at every node. An injection can
equivalently reorder the axes or select a live part of the dot.
The same injection acts on both readers. -/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiState
open PackedHistory (Batch)
open PackedRestriction (Node Tree)
open Interpolate (Reorders)
universe u
variable {K : Type u} [CommRing K] {s I H : Nat} {j : Job} {A B C V W : Dots}
  {l : List Job} {F G : Shapes s}
noncomputable section
open scoped Classical

structure Relabel (A B : Dots) where
  send : ∀ i, Fin (B i) → Fin (A i)
  inj : ∀ i, Function.Injective (send i)

namespace Relabel

def inclusion (h : Fits B A) : Relabel A B where
  send i := Fin.castLE (h i)
  inj i _ _ := (cast_eq (h i) _ _).mp

def same (A : Dots) := inclusion (Fits.refl A)

def compose (p : Relabel A B) (q : Relabel B C) : Relabel A C where
  send i := p.send i ∘ q.send i
  inj i _ _ h := q.inj i (p.inj i h)

def wire (p : Relabel A B) (i k : Fin 3) (π : Fin s → Fin s)
    (x : Coord I (B i) (B k) s) : Coord I (A i) (A k) s :=
  (x.1,p.send i x.2.1,p.send k x.2.2.1,x.2.2.2 ∘ π)

theorem wire_mem (p : Relabel A B) (i k : Fin 3)
    {π : Fin s → Fin s} (eq : F = G ∘ π) (f : Shape → Nat) {x : Coord I (B i) (B k) s}
    (mem : x ∈ schedule I (B i) (B k) (f ∘ G)) :
    p.wire i k π x ∈ schedule I (A i) (A k) (f ∘ F) := by
  subst F
  exact scheduled.mpr (fun i => scheduled.mp mem (π i))

theorem send_same (p : Relabel A B) (i : Fin 3) (x y : Fin (B i)) :
    p.send i x = p.send i y ↔ x = y := ⟨fun h => p.inj i h,congrArg _⟩

theorem good (p : Relabel A B) {π : Fin s → Fin s} (perm : Reorders π) (eq : F = G ∘ π)
    (x : (config I B G).X) (y : (config I B G).Y) (z : (config I B G).Z) :
    (config I A F).good (p.wire 2 1 π x) (p.wire 0 2 π y) (p.wire 1 0 π z) ↔
    (config I B G).good x y z := by
  subst F
  simp only [Config.good,config,wire,send_same,Function.comp_apply]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ⟨?_,fun h i => h (π i)⟩))
  intro h i
  obtain ⟨j,rfl⟩ := onto perm i
  exact h j

def restrict (p : Relabel A B) (K : Type u) [CommRing K] (I : Nat)
    {π : Fin s → Fin s} (perm : Reorders π) (eq : F = G ∘ π) :
    Restriction ((config I A F).tensor K) ((config I B G).tensor K) := by
  refine ⟨_,route_valid (B:=(config I B G).tensor K) (Config.distinct (config I A F))
    (p.wire 2 1 π) (p.wire 0 2 π) (p.wire 1 0 π)
    (fun _ => p.wire_mem _ _ eq Shape.x) (fun _ => p.wire_mem _ _ eq Shape.y)
    (fun _ => p.wire_mem _ _ eq Shape.z) ?_⟩
  intro x _ y _ z _
  refine @ite_cond_congr K _ _ ?_ ?_ 1 0 (propext (p.good (I:=I) perm eq x y z))

def route (p : Relabel A B) (K : Type u) [CommRing K] (I : Nat) (F : Shapes s) :
    Restriction ((config I A F).tensor K) ((config I B F).tensor K) :=
  p.restrict K I (π:=id) (by simp [Reorders]) rfl

end Relabel

/-- The active axes are `widths` and the full digits, not new
copies cut from a flat quotient. Unchanged axes are indexed by
`Q`; `openAt` locates these axes and the digit tuple. -/
structure Frame (K : Type u) [CommRing K] (j : Job) (V : Dots) where
  method : Method K j
  widths : Fin j.batch.s → Nat
  Q : Nat
  openAt : Relabel V (place j.batch V (Q * method.cost widths))

namespace Frame
variable (f : Frame K j V)

def entry := place j.batch V (f.Q * f.method.cost f.widths)
def leave (a : Layout s j) (h : PackedHistory.Rank j.batch) :=
  place j.batch V (f.Q * f.method.give a f.widths h)

theorem entry_eq : f.entry j.batch.held = f.Q*f.method.cost f.widths := by simp [entry,place]

theorem leave_eq (a : Layout s j) (h : PackedHistory.Rank j.batch) :
    place j.batch f.entry (f.Q * f.method.give a f.widths h) = f.leave a h := by
  funext i
  unfold leave entry place
  split <;> simp_all

def core (I : Nat) (a : Layout s j) :
    Node ((config I f.entry a.start).tensor K)
      (fun h => (config I (f.leave a h) (a.next h)).tensor K) := by
  have g := f.method.node a I f.entry f.Q f.widths (Nat.le_of_eq f.entry_eq.symm)
  simp only [f.leave_eq] at g
  exact g

def step (I : Nat) (a : Layout s j) :
    Node ((config I V a.start).tensor K)
      (fun h => (config I (f.leave a h) (a.next h)).tensor K) where
  step h := (f.openAt.route K I a.start).thenDo ((f.core I a).step h)
  zero i j k ne x hx y hy z hz :=
    (Maps.apply (f.openAt.route K I a.start).valid _ _ _).trans
      ((f.core I a).zero i j k ne x hx y hy z hz)

def sorted (I : Nat) (a : Layout s j) :
    Node ((config I V a.start).tensor K)
      (fun h => (config I (f.leave a h) a.finish).tensor K) where
  step h := ((f.step I a).step h).thenDo (sortBranch a K I _ h)
  zero i j k ne x _ y _ z _ :=
    PackedRestriction.continued _ _ _ _ _ _ ((f.step I a).zero i j k ne) x y z

end Frame
end
end ThinMatmul.PackedBranch.Parallel
