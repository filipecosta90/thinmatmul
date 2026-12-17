import ChainRoutePhase

/-! Exact monomial and shared coordinates of a physical address
at any intermediate time. Rotating one axis only swaps the two
shared entries and keeps the monomial unchanged. -/
namespace ThinMatmul.ReaderPolicy.Snapshot
open BlockVariance BlockVariance.Reader ReaderResidue
variable {N : ℕ} {p : Shape N} (z : Snapshot p) (x : p.Point)
    (M : ℕ) (U : Bool → ℕ)

def reveals : Prop :=
  ∃ y : z.now.Point, z.chart.put y = x ∧ y.2.2.val.val = M ∧ ∀ b, Shape.coord y b = U b

theorem reveals_project {r : Shape N} (e : r = z.now) (h : z.reveals x M U) :
    ∃ y : r.Point, (z.project r e).put y = x ∧ y.2.2.val.val = M ∧ ∀ b, Shape.coord y b = U b := by
  subst r
  exact h

theorem reveal_axes {r : Shape N} (f : Chart r.Point p.Point) (a : Bool) (y : r.Point)
    (put : f.put y = x) (mono : y.2.2.val.val = M) (share : ∀ b, Shape.coord y b = U b) :
    ∃ u : (r.orient a).Point, f.put ((r.axes a).run u) = x ∧
      u.2.2.val.val = M ∧ u.1.val = U a ∧ u.2.1.val = U (!a) := by
  cases a
  · exact ⟨y,put,mono,share false,share true⟩
  · exact ⟨(y.2.1,y.1,y.2.2),put,mono,share true,share false⟩

theorem before {m : ℕ} {D : Digits N m} {k : Fin m} {r : D.Labels → Shape N}
    (f : History D) (ok : f.Fits r) (b : D.Labels)
    (x : (r b).Point) (c : Safe D k) (e : f.pick k b = some c)
    (h : (atTime f ok b k.val).reveals x M U) :
    let t := (f.rounds ok k).prior b c.toChoice (congrArg (Option.map Safe.toChoice) e)
    ∃ u : (c.base.orient c.other).Point, t.put ((c.base.axes c.other).run u) = x ∧
      u.2.2.val.val = M ∧ u.1.val = U c.other ∧ u.2.1.val = U (!c.other) := by
  obtain ⟨y,put,mono,share⟩ := reveals_project _ _ _ _ (ok k b c e) h
  dsimp only
  rw [prior f ok b k c e]
  exact reveal_axes x M U _ c.other y put mono share

theorem after {m : ℕ} {D : Digits N m} {k : Fin m} {r : D.Labels → Shape N}
    (f : History D) (ok : f.Fits r) (l : D.Labels)
    (x : (r l).Point) (c : Safe D k) (e : f.pick k l = some c)
    (h : (atTime f ok l (k.val+1)).reveals x M U)
    {bit : Bool} (rank : (l k).1 = bit) :
    let t := (f.rounds ok k).prior l c.toChoice (congrArg (Option.map Safe.toChoice) e)
    ∃ u : (c.child bit).Point, t.put ((c.chart bit).put u) = x ∧
      u.2.2.val.val = M ∧ u.1.val = U false ∧ u.2.1.val = U true := by
  rw [selected f ok l k c e,rank] at h
  obtain ⟨y,put,mono,share⟩ := h
  exact ⟨y,put,mono,share false,share true⟩

end ThinMatmul.ReaderPolicy.Snapshot

namespace ThinMatmul.ReaderPolicy.Setup
open BlockVariance BlockVariance.Reader ReaderResidue
open PackedHistory (History execute)
noncomputable section
variable {R : Type} [Lean.Grind.CommRing R] {N : ℕ} {l : List (Reader R N)}
    {a : Reader R N} (S : Setup l) (i : Cursor a l) (q : Word l)
    (v : History S.batches) (t : ℕ)

def Records (x : Local a) (M : ℕ) (U : Bool → ℕ) :=
  S.earlier i v t x.1 ∧ (S.station i q t x.1).reveals x.2 M
    (fun b => U (Shared.front S.leg i.index S.policy v t != b))

def Image {s : ℕ} (x : Space l) (M : Fin s → ℕ) (U : Bool → Fin s → ℕ) :=
  ∀ {a} (i : Cursor a l) (j : Fin s), i.index = j.val →
    S.Records i q v t (i.read x) (M j) (fun b => U b j)

end
end ThinMatmul.ReaderPolicy.Setup
