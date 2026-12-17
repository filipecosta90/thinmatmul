import ChainRouteCorner

/-! The active matrix entries have the same values on a causally
selected reader with earlier chart changes. -/
namespace ThinMatmul.ReaderResidue
open Lean.Grind ReaderSwap
universe u
variable {K : Type u} [CommRing K] {N m : Nat} {D : Digits N m}
    {k : Fin m} {P : D.Labels → Shape N}

theorem Chart.put_inj {I J : Type} (f : Chart I J) (x y : I) (h : f.put x = f.put y) : x = y := by
  have e := congrArg f.get h
  rw [f.left,f.left] at e
  exact Option.some.inj e

theorem Fiber.gather_delta (f : Fiber D k P) (a : Active D k) (x y : D.Labels)
    (ex : f.pick x = some a) (ey : f.pick y = some a) (eq : Earlier D k x y) (i : a.shape.Point) :
    f.gather x a ex (Layer.delta (K:=K) ⟨y,(f.chart y a ey).put i⟩) = Layer.delta ⟨y,i⟩ := by
  funext z
  obtain ⟨b,j⟩ := z
  by_cases eb : b = y
  · subst b
    rw [Fiber.gather,dite_eq_left eq]
    have iff : (f.chart y a ey).put j = (f.chart y a ey).put i ↔ j = i :=
      ⟨(f.chart y a ey).put_inj _ _,congrArg _⟩
    simp [Layer.delta,iff]
  · simp only [Fiber.gather]
    split <;> simp [Layer.delta,eb]

theorem Rounds.active_delta (f : Rounds D k P) (c : Safe D k) (x y : D.Labels)
    (ex : f.select x = some c.toChoice) (ey : f.select y = some c.toChoice)
    (eq : Earlier D k x y) (q : Bool)
    (i j : c.toChoice.active.shape.Point) :
    (f.split K).map
      (Layer.delta ⟨y,(f.prior y _ ey).put ((c.chart q).put
        ((c.toChoice.active.returns q (c.fits q)).run i))⟩)
      ⟨x,(f.prior x _ ex).put (c.toChoice.chart.put j)⟩ =
      c.toChoice.active.site.action (Layer.delta ⟨y,i⟩) ⟨x,j⟩ := by
  rw [c.put_returned,f.active _ _ _ ex]
  have g := f.fiber.gather_delta (K:=K) c.toChoice.active x y
    (f.pick _ _ ex) (f.pick _ _ ey) eq i
  rw [f.chart_eq y _ ey] at g
  rw [show (f.prior y _ ey).put (c.toChoice.chart.put i) =
    (c.toChoice.chart.thenDo (f.prior y _ ey)).put i from rfl,g]
  rfl

theorem Site.early {p : Shape N} (a : Site D k p) (l : D.Labels) (j : Fin p.v) (q : Bool) :
    Earlier D k l (a.flag l j q) := fun v hv => (D.there k l _ v (by omega)).symm

namespace Safe
variable (f : Rounds D k P) (c : Safe D k) (l : D.Labels) (e : f.select l = some c.toChoice)
    (i : Fin c.toChoice.active.shape.w) (j : Fin c.toChoice.active.shape.v)
    (r : c.toChoice.active.site.Residue)

theorem flag_select (q : Bool) (e : f.select l = some c.toChoice) :
    f.select (c.toChoice.active.site.flag l j q) = some c.toChoice :=
  (f.stable _ _ (c.toChoice.active.site.early l j q)).symm.trans e

def incoming (q : Bool) (x : Site.Row D k q) (e : f.select l = some c.toChoice) :
    Fiber.Space P :=
  let y := c.toChoice.active.site.flag l j q
  ⟨y,(f.prior y _ (c.flag_select f l j q e)).put
    (c.toChoice.chart.put (c.toChoice.active.site.localPoint i j r q x))⟩

def sent (q : Bool) (x : Site.Row D k q) : (c.child q).Point :=
  (c.toChoice.active.returns q (c.fits q)).run
    (c.toChoice.active.site.localPoint i j r q x)

def outgoing (q : Bool) (x : Site.Row D k q) (e : f.select l = some c.toChoice) :
    Fiber.Space P :=
  let y := c.toChoice.active.site.flag l j q
  ⟨y,(f.prior y _ (c.flag_select f l j q e)).put
    ((c.chart q).put (c.sent i j r q x))⟩

theorem entry (q b : Bool) (x : Site.Row D k q) (z : Site.Row D k b)
    (e : f.select l = some c.toChoice) :
    (f.split K).map (Layer.delta (c.outgoing f l i j r q x e)) (c.incoming f l i j r b z e) =
      Site.corner K (D.second k) q b (D.pos k) c.toChoice.active.site.div r x z := by
  have same : Earlier D k (c.toChoice.active.site.flag l j b)
      (c.toChoice.active.site.flag l j q) := fun v hv =>
    (c.toChoice.active.site.early l j b v hv).symm.trans (c.toChoice.active.site.early l j q v hv)
  exact (f.active_delta c _ _ (c.flag_select f l j b e) (c.flag_select f l j q e)
    same q _ _).trans (c.toChoice.active.site.corner_eq _ _ _ _ _ _ _ _)

end Safe
end ThinMatmul.ReaderResidue
