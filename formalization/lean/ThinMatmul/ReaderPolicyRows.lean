import ThinMatmul.ReaderPolicyPrefix

/-!
# Local rows depend only on the valid history

Off a prescribed history the same selector can use different policies
on two different tuples of external labels. On that history, even the
gathered off-diagonal inputs agree: the alternative local label
retains every previous digit, hence also its active classes.
-/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind ReaderResidue
open ThinMatmul.SpareCopies (Vec)
universe u
variable {K : Type u} [CommRing K] {N m : Nat}
    {D : Digits N m} {p : D.Labels → Shape N} {k : Fin m}

namespace Snapshot
variable {b : Shape N}

def project (z : Snapshot b) (c : Shape N) (e : c = z.now) : Chart c.Point b.Point :=
  (Change.matchBase _ _ e).thenDo z.chart

theorem project_eq {z z' : Snapshot b} (c : Shape N) (e : c = z.now)
    (e' : c = z'.now) (same : z = z') : z.project c e = z'.project c e' := by
  subst z'
  rfl

theorem same_prior (f g : History D) (ok : f.Fits p) (ok' : g.Fits p)
    (x : D.Labels) (k : Fin m) (e : ∀ j, j ≤ k → f.pick j x = g.pick j x)
    (c : Safe D k) (hf : f.pick k x = some c) (hg : g.pick k x = some c) :
    (f.rounds ok k).prior x c.toChoice (congrArg (Option.map Safe.toChoice) hf) =
    (g.rounds ok' k).prior x c.toChoice (congrArg (Option.map Safe.toChoice) hg) := by
  rw [prior _ _ _ _ _ hf,prior _ _ _ _ _ hg]
  exact project_eq c.base (ok _ _ _ hf) (ok' _ _ _ hg)
    (agree f g ok ok' x k.val (fun j hj => e _ (by omega)))

theorem same_pick (f g : History D) (ok : f.Fits p) (ok' : g.Fits p)
    (x : D.Labels) (k : Fin m) (e : f.pick k x = g.pick k x) :
    (f.fibers ok k).pick x = (g.fibers ok' k).pick x :=
  congrArg (Option.map Choice.active) (congrArg (Option.map Safe.toChoice) e)

theorem same_chart (f g : History D) (ok : f.Fits p) (ok' : g.Fits p)
    (x : D.Labels) (k : Fin m) (e : ∀ j, j ≤ k → f.pick j x = g.pick j x)
    (a : Active D k) (hf : (f.fibers ok k).pick x = some a)
    (hg : (g.fibers ok' k).pick x = some a) :
    (f.fibers ok k).chart x a hf = (g.fibers ok' k).chart x a hg := by
  cases h : f.pick k x with
  | none =>
    change ((f.pick k x).map Safe.toChoice).map Choice.active = some a at hf
    rw [h] at hf; contradiction
  | some c =>
    have h' := (e k (by omega)).symm.trans h
    have s1 : (f.rounds ok k).select x = some c.toChoice :=
      congrArg (Option.map Safe.toChoice) h
    have s2 : (g.rounds ok' k).select x = some c.toChoice :=
      congrArg (Option.map Safe.toChoice) h'
    have eq : a = c.toChoice.active :=
      Option.some.inj (hf.symm.trans ((f.rounds ok k).pick _ _ s1))
    subst a
    exact ((f.rounds ok k).chart_eq x _ s1).trans
      ((congrArg (Chart.thenDo c.toChoice.chart) (same_prior f g ok ok' x k e c h h')).trans
        ((g.rounds ok' k).chart_eq x _ s2).symm)

end Snapshot

theorem local_row (f g : Fiber D k p) (x : D.Labels)
    (picks : f.pick x = g.pick x)
    (charts : ∀ y, Earlier D k x y → ∀ a (hf : f.pick y = some a) (hg : g.pick y = some a),
      f.chart y a hf = g.chart y a hg)
    (j : (p x).Point) (v : Vec K (Fiber.Space p)) :
    (f.split K).map v ⟨x,j⟩ = (g.split K).map v ⟨x,j⟩ := by
  cases hf : f.pick x with
  | none => exact (f.skipped v x hf j).trans (g.skipped v x (picks.symm.trans hf) j).symm
  | some a =>
    have hg := picks.symm.trans hf
    have chart := charts x (fun _ _ => rfl) a hf hg
    have gathered : f.gather x a hf v = g.gather x a hg v := by
      funext z
      unfold Fiber.gather
      split
      · rename_i hy
        rw [charts z.1 hy a ((f.stable x z.1 hy).symm.trans hf)
          ((g.stable x z.1 hy).symm.trans hg)]
      · rfl
    change (f.diag K x).f (Window.part v x) j + f.spill v ⟨x,j⟩ =
      (g.diag K x).f (Window.part v x) j + g.spill v ⟨x,j⟩
    rw [f.diag_pick x a hf,g.diag_pick x a hg,f.spill_pick _ ⟨x,j⟩ a hf,
      g.spill_pick _ ⟨x,j⟩ a hg,chart,gathered]

end ThinMatmul.ReaderPolicy

namespace ThinMatmul.ReaderPolicy.Setup
open Lean.Grind BlockVariance BlockVariance.Reader ReaderResidue
open ThinMatmul.SpareCopies (Vec)
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a : Reader K N} (s : Setup l)

theorem same_chart (i : Cursor a l) (k : Fin a.m) (q q' : Word l)
    (w : PackedHistory.History s.batches) (eq : s.Valid q w) (eq' : s.Valid q' w)
    (x : a.D.Labels) (matchx : s.Aligned i k x w) (b : Active a.D k)
    (hf : (s.rounds i k q).fiber.pick x = some b)
    (hg : (s.rounds i k q').fiber.pick x = some b) :
    (s.rounds i k q).fiber.chart x b hf = (s.rounds i k q').fiber.chart x b hg :=
  Snapshot.same_chart _ _ (s.fits i k q) (s.fits i k q') x k
    (s.aligned_pick i k q q' w eq eq' x matchx) b hf hg

theorem same_row (i : Cursor a l) (k : Fin a.m) (q q' : Word l)
    (w : PackedHistory.History s.batches) (eq : s.Valid q w) (eq' : s.Valid q' w)
    (x : a.D.Labels) (matchx : s.Aligned i k x w)
    (j : (a.shape x).Point) (v : Vec K (Local a)) :
    @Window.Split.map K _ N a.m a.D a.shape a.eq (s.select i k q) v ⟨x,j⟩ =
    @Window.Split.map K _ N a.m a.D a.shape a.eq (s.select i k q') v ⟨x,j⟩ :=
  local_row _ _ x (Snapshot.same_pick _ _ (s.fits i k q) (s.fits i k q') x k
    (s.aligned_pick i k q q' w eq eq' x matchx k (by omega)))
    (fun y hy => s.same_chart i k q q' w eq eq' y (s.aligned_earlier i k x y w matchx hy)) j v

end ThinMatmul.ReaderPolicy.Setup
