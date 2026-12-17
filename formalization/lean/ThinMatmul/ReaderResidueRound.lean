import ThinMatmul.ReaderResidueFiber

/-!
# Rounding either shared index and leaving the tail in place

Select the active index by a permutation of the two shared axes,
round it down to a multiple of a₀a₁ and embed the rounded part by
the initial segment. Both the decision to skip and the choice of
axis can depend on the earlier digits.
-/

namespace ThinMatmul.ReaderResidue
open Lean.Grind ThinMatmul.ReaderSwap
open ThinMatmul.SpareCopies (Vec)
universe u
variable {K : Type u} [CommRing K] {N m n : Nat}

namespace Shape
variable (p : Shape N)

def orient (other : Bool) : Shape N :=
  if other then {p with v := p.w, w := p.v, first := p.second, second := p.first} else p

def axes (other : Bool) : Iso (p.orient other).Point p.Point := by
  cases other
  · exact .same _
  · exact ⟨fun z => (z.2.1,z.1,z.2.2),fun z => (z.2.1,z.1,z.2.2),
      fun _ => rfl,fun _ => rfl⟩

def trim (s : Bool) (hn : 0 < n) : Shape N :=
  {p with v := rounded s n p.v, first := Nat.le_trans (round_loss hn s p.v).1 p.first}

def trimChart (s : Bool) (hn : 0 < n) : Chart (p.trim s hn).Point p.Point where
  put i := (Fin.castLE (round_loss hn s p.v).1 i.1,i.2)
  get j := if h : j.1.val < rounded s n p.v then some (⟨j.1.val,h⟩,j.2) else none
  left i := by
    have e : i.1.val < rounded s n p.v := i.1.isLt
    exact dite_eq_left e
  right j i h := by
    split at h
    · rw [← Option.some.inj h]
      rfl
    · contradiction

theorem trim_inside (s : Bool) (hn : 0 < n) (i : (p.trim s hn).Point) :
    ((p.trimChart s hn).put i).1.val = i.1.val ∧
      ((p.trimChart s hn).put i).2 = i.2 := ⟨rfl,rfl⟩

theorem trim_idle (s : Bool) (hn : 0 < n) (j : p.Point) :
    (p.trimChart s hn).get j = none ↔ rounded s n p.v ≤ j.1.val := by
  simp only [trimChart]
  split <;> simp <;> omega

end Shape

structure Choice (D : Digits N m) (k : Fin m) where
  base : Shape N
  other : Bool
  h : Nat
  positive : 0 < h
  div : base.d ∣ h
  len : base.L = (D.n k+1)*h

namespace Choice
variable {D : Digits N m} {k : Fin m} (c : Choice D k)

def active : Active D k where
  shape := (c.base.orient c.other).trim (D.second k) (D.pos k)
  site := {
    h := c.h
    positive := c.positive
    div := by cases e : c.other <;> exact c.div
    len := by cases e : c.other <;> exact c.len
    ready := ready_rounded _ _ _ }

def chart : Chart c.active.shape.Point c.base.Point :=
  ((c.base.orient c.other).trimChart (D.second k) (D.pos k)).thenDo
    (.ofIso (c.base.axes c.other))

def activeSize := (c.base.orient c.other).v

def axis (z : c.base.Point) := ((c.base.axes c.other).undo z).1.val

theorem axis_eq (z : c.base.Point) :
    c.axis z = if c.other then z.2.1.val else z.1.val := by
  cases c with | mk base other _ _ _ _ => cases other <;> rfl

theorem outside (z : c.base.Point) :
    c.chart.get z = none ↔ rounded (D.second k) (D.n k) c.activeSize ≤ c.axis z :=
  (c.base.orient c.other).trim_idle (D.second k) (D.pos k) ((c.base.axes c.other).undo z)

theorem tail_bound :
    c.active.shape.v ≤ c.activeSize ∧
      c.activeSize < c.active.shape.v + chunk (D.second k) (D.n k) :=
  round_loss (D.pos k) _ _

end Choice

structure Rounds (D : Digits N m) (k : Fin m) (p : D.Labels → Shape N) where
  select : D.Labels → Option (Choice D k)
  stable : ∀ x y, Earlier D k x y → select x = select y
  prior : ∀ x c, select x = some c → Chart c.base.Point (p x).Point

namespace Rounds
variable {D : Digits N m} {k : Fin m} {p : D.Labels → Shape N} (f : Rounds D k p)

def chart (x : D.Labels) (a : Active D k)
    (e : (f.select x).map Choice.active = some a) : Chart a.shape.Point (p x).Point :=
  match h : f.select x with
  | none => by rw [h] at e; contradiction
  | some c => by
    have eq : c.active = a := Option.some.inj ((congrArg (Option.map Choice.active) h).symm.trans e)
    exact eq ▸ c.chart.thenDo (f.prior x c h)

def fiber : Fiber D k p where
  pick x := (f.select x).map Choice.active
  stable _ _ e := congrArg _ (f.stable _ _ e)
  chart := f.chart

def split (K : Type u) [CommRing K] : Window.Split (D := D) K p := f.fiber.split K

theorem pick (x : D.Labels) (c : Choice D k) (e : f.select x = some c) :
    f.fiber.pick x = some c.active := congrArg (Option.map Choice.active) e

theorem chart_eq (x : D.Labels) (c : Choice D k) (e : f.select x = some c) :
    f.fiber.chart x c.active (f.pick x c e) = c.chart.thenDo (f.prior x c e) := by
  change f.chart x c.active (f.pick x c e) = _
  unfold chart
  split
  · grind
  · rename_i c' h'
    have he := Option.some.inj (e.symm.trans h')
    subst c'
    rfl

theorem skipped (v : Vec K (Fiber.Space p)) (x : D.Labels) (e : f.select x = none)
    (j : (p x).Point) : (f.split K).map v ⟨x,j⟩ = v ⟨x,j⟩ :=
  f.fiber.skipped v x (congrArg (Option.map Choice.active) e) j

theorem tail (v : Vec K (Fiber.Space p)) (x : D.Labels) (c : Choice D k)
    (e : f.select x = some c) (j : c.base.Point)
    (idle : rounded (D.second k) (D.n k) c.activeSize ≤ c.axis j) :
    (f.split K).map v ⟨x,(f.prior x c e).put j⟩ = v ⟨x,(f.prior x c e).put j⟩ := by
  apply f.fiber.idle v x c.active (f.pick _ _ e)
  rw [f.chart_eq x c e]
  simp only [Chart.thenDo,(f.prior x c e).left,Option.bind_some]
  exact (c.outside j).mpr idle

theorem active (v : Vec K (Fiber.Space p)) (x : D.Labels) (c : Choice D k)
    (e : f.select x = some c) (j : c.active.shape.Point) :
    (f.split K).map v ⟨x,(f.prior x c e).put (c.chart.put j)⟩ =
      (c.active.site.split K).map (f.fiber.gather x c.active (f.pick _ _ e) v) ⟨x,j⟩ := by
  have h := f.fiber.active v x c.active (f.pick _ _ e) j
  rw [f.chart_eq x c e] at h
  exact h

end Rounds

end ThinMatmul.ReaderResidue
