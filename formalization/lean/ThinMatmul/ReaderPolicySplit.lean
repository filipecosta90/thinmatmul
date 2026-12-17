import ThinMatmul.ReaderPolicyHistory

/-!
# Causal split matrices including their coordinate charts

The entire local split is unchanged when any label at the same or
a later batch changes. The matrix still reads the local current class
on each row, and it also reads unused slots in the prior batches.
-/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind BlockVariance BlockVariance.Reader ReaderResidue
open ThinMatmul.SpareCopies (Vec)
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a b : Reader K N}

private def withEq {p : a.D.Labels → Shape N}
    {d' : DecidableEq (Sigma (Window.Point p))}
    (d : DecidableEq (Sigma (Window.Point p)))
    (v : @Window.Split K _ N a.m a.D p d') : @Window.Split K _ N a.m a.D p d where
  k := @Window.Split.k K _ N a.m a.D p d' v
  map := @Window.Split.map K _ N a.m a.D p d' v
  linear := @Window.Split.linear K _ N a.m a.D p d' v
  diag := @Window.Split.diag K _ N a.m a.D p d' v
  agrees := by
    have eq := Subsingleton.elim d d'
    subst d
    exact v.agrees
  routed := by
    have eq := Subsingleton.elim d d'
    subst d
    exact v.routed

namespace Setup
variable (s : Setup l)

def rounds (i : Cursor a l) (k : Fin a.m) (q : Word l) : Rounds a.D k a.shape :=
  (s.history i k q).rounds (s.fits i k q) k

def select (i : Cursor a l) (k : Fin a.m) (q : Word l) : Split a :=
  withEq (a := a) a.eq ((s.rounds i k q).split K)

theorem select_k (i : Cursor a l) (k : Fin a.m) (q : Word l) :
    @Window.Split.k K _ N a.m a.D a.shape a.eq (s.select i k q) = k := rfl

theorem prefix_select (i : Cursor a l) (k : Fin a.m) {q q' : Word l}
    (e : s.layout.Before (s.layout.time i k) q q') :
    s.select i k q = s.select i k q' := by
  have h := s.history_eq i k e
  unfold select rounds
  congr

/-- The same proof handles the current selector and every earlier
selector, whether the selected roots coincide or not. -/
theorem unchanged (i : Cursor a l) (k : Fin a.m) (j : Cursor b l) (t : Fin b.m)
    (q : Word l) (x : a.D.Labels) (agree : i.Agrees k q x)
    (early : s.layout.time j t ≤ s.layout.time i k) :
    s.select j t (i.replace q x) = s.select j t q :=
  s.prefix_select j t
    (Layout.Before.mono (s.layout.before_replace i k q x agree) early)

theorem rounds_pick (i : Cursor a l) (k : Fin a.m) (q : Word l) :
    (s.rounds i k q).select (i.label q) = (s.pick i k q).map Safe.toChoice := by
  simp [rounds,History.rounds,history]

theorem idle (i : Cursor a l) (k : Fin a.m) (q : Word l) (h : s.pick i k q = none)
    (v : Vec K (Local a)) (j : (a.shape (i.label q)).Point) :
    @Window.Split.map K _ N a.m a.D a.shape a.eq (s.select i k q) v ⟨i.label q,j⟩ = v ⟨i.label q,j⟩ :=
  (s.rounds i k q).skipped v _ (by rw [s.rounds_pick,h]; rfl) _

theorem skipped (i : Cursor a l) (k : Fin a.m) (q : Word l)
    (h : s.source i k q = none) (v : Vec K (Local a)) (j : (a.shape (i.label q)).Point) :
    @Window.Split.map K _ N a.m a.D a.shape a.eq (s.select i k q) v ⟨i.label q,j⟩ = v ⟨i.label q,j⟩ :=
  s.idle i k q (by simp [pick,test,h]) v j

theorem invalid (i : Cursor a l) (k : Fin a.m) (q : Word l)
    (h : s.frame q (s.layout.time i k) = none)
    (v : Vec K (Local a)) (j : (a.shape (i.label q)).Point) :
    @Window.Split.map K _ N a.m a.D a.shape a.eq (s.select i k q) v ⟨i.label q,j⟩ = v ⟨i.label q,j⟩ :=
  s.skipped i k q (by simp [source,h]) v j

theorem live (i : Cursor a l) (k : Fin a.m) (q : Word l) (f : Frame Nat)
    (h : s.source i k q = some f)
    (room : s.Room i k f (s.current i q k.val)) :
    s.pick i k q = some (s.safe i k f (s.current i q k.val) room) := by
  simp [pick,test,h,room]

theorem selected (i : Cursor a l) (k : Fin a.m) (q : Word l) (c : Safe a.D k)
    (h : s.pick i k q = some c) :
    (s.rounds i k q).select (i.label q) = some c.toChoice := by
  rw [s.rounds_pick,h]; rfl

theorem live_slot (i : Cursor a l) (k : Fin a.m) (q : Word l) (c : Safe a.D k)
    (h : s.pick i k q = some c) (v : Vec K (Local a)) (j : c.toChoice.active.shape.Point) :
    let f := s.rounds i k q
    let x := i.label q
    let e := s.selected i k q c h
    @Window.Split.map K _ N a.m a.D a.shape a.eq (s.select i k q) v ⟨x,(f.prior x c.toChoice e).put (c.toChoice.chart.put j)⟩ =
      (c.toChoice.active.site.split K).map
        (f.fiber.gather x c.toChoice.active (f.pick _ _ e) v) ⟨x,j⟩ :=
  (s.rounds i k q).active v _ _ (s.selected i k q c h) j

theorem tail_slot (i : Cursor a l) (k : Fin a.m) (q : Word l) (c : Safe a.D k)
    (h : s.pick i k q = some c) (v : Vec K (Local a)) (j : c.base.Point)
    (tail : ReaderSwap.rounded (a.D.second k) (a.D.n k) c.toChoice.activeSize ≤
      c.toChoice.axis j) :
    let z := (s.rounds i k q).prior (i.label q) c.toChoice (s.selected i k q c h)
    @Window.Split.map K _ N a.m a.D a.shape a.eq (s.select i k q) v ⟨i.label q,z.put j⟩ = v ⟨i.label q,z.put j⟩ :=
  (s.rounds i k q).tail v _ _ (s.selected i k q c h) j tail

end Setup
end ThinMatmul.ReaderPolicy
