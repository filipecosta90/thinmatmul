import ThinMatmul.ReaderResidueAdvance

/-!
# A sequence of rounded splits on fixed physical addresses

A chronological assignment specifies a split or a skip from the
earlier digits. It need only match the current shape. Every chart
is constructed by composing the physical return maps. No local
matrix, route, or support bound is an input to this construction.
-/

namespace ThinMatmul.ReaderResidue
variable {N m : Nat} {D : Digits N m} {p : D.Labels → Shape N}

structure Change (N : Nat) where
  before : Shape N
  after : Shape N
  chart : Chart after.Point before.Point

namespace Change

def shape (base : Shape N) (plan : Nat → Option (Change N)) : Nat → Shape N
  | 0 => base
  | i+1 => (plan i).elim (shape base plan i) Change.after

def matchBase (a b : Shape N) (e : a = b) : Chart a.Point b.Point := by
  subst b
  exact .same _

def one (base : Shape N) (o : Option (Change N))
    (fit : ∀ c, o = some c → c.before = base) :
    Chart (o.elim base Change.after).Point base.Point := by
  cases o with
  | none => exact .same _
  | some c => exact c.chart.thenDo (matchBase _ _ (fit c rfl))

def Coordinates (base : Shape N) (plan : Nat → Option (Change N)) :=
  ∀ i c, plan i = some c → c.before = shape base plan i

def chartAt (base : Shape N) (plan : Nat → Option (Change N))
    (fit : Coordinates base plan) :
    (i : Nat) → Chart (shape base plan i).Point base.Point
  | 0 => .same _
  | i+1 => (one (shape base plan i) (plan i) (fit i)).thenDo (chartAt base plan fit i)

theorem skipped (base : Shape N) (plan : Nat → Option (Change N))
    (i : Nat) (h : plan i = none) : shape base plan (i+1) = shape base plan i := by
  rw [shape,h]
  rfl

theorem selected (base : Shape N) (plan : Nat → Option (Change N))
    (i : Nat) (c : Change N) (h : plan i = some c) : shape base plan (i+1) = c.after := by
  rw [shape,h]
  rfl

end Change

structure History (D : Digits N m) where
  pick : ∀ k, D.Labels → Option (Safe D k)
  stable : ∀ k x y, Earlier D k x y → pick k x = pick k y

namespace History
variable (f : History D)

def change (x : D.Labels) (k : Fin m) (c : Safe D k) : Change N :=
  ⟨c.base,c.child (x k).fst,c.chart (x k).fst⟩

def plan (x : D.Labels) (i : Nat) : Option (Change N) :=
  if hi : i < m then (f.pick ⟨i,hi⟩ x).map (change x ⟨i,hi⟩) else none

def current (p : D.Labels → Shape N) (x : D.Labels) (i : Nat) :=
  Change.shape (p x) (f.plan x) i

theorem initial (p : D.Labels → Shape N) (x : D.Labels) :
    f.current p x 0 = p x := rfl

theorem selected (p : D.Labels → Shape N) (x : D.Labels) (k : Fin m)
    (c : Safe D k) (h : f.pick k x = some c) :
    f.current p x (k.val+1) = c.child (x k).fst :=
  Change.selected _ _ _ (change x k c) (by simp [plan,h])

theorem skipped (p : D.Labels → Shape N) (x : D.Labels) (k : Fin m)
    (h : f.pick k x = none) :
    f.current p x (k.val+1) = f.current p x k.val :=
  Change.skipped _ _ _ (by simp [plan,h])

def Fits (p : D.Labels → Shape N) :=
  ∀ k x c, f.pick k x = some c → c.base = f.current p x k.val

theorem fits_plan (ok : f.Fits p) (x : D.Labels) :
    Change.Coordinates (p x) (f.plan x) := by
  intro i c h
  unfold plan at h
  split at h
  · rename_i hi
    obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ok ⟨i,hi⟩ x s hs
  · contradiction

def coordinates (ok : f.Fits p) (x : D.Labels) (i : Nat) :
    Chart (f.current p x i).Point (p x).Point :=
  Change.chartAt _ _ (f.fits_plan ok x) i

def prior (ok : f.Fits p) (x : D.Labels) (k : Fin m) (c : Choice D k)
    (e : (f.pick k x).map Safe.toChoice = some c) : Chart c.base.Point (p x).Point := by
  match h : f.pick k x with
  | none => rw [h] at e; contradiction
  | some s =>
    have eq : s.toChoice = c := Option.some.inj
      ((congrArg (Option.map Safe.toChoice) h).symm.trans e)
    have base : c.base = f.current p x k.val :=
      (congrArg Choice.base eq.symm).trans (ok k x s h)
    exact (Change.matchBase _ _ base).thenDo (f.coordinates ok x k.val)

def rounds (ok : f.Fits p) (k : Fin m) : Rounds D k p where
  select x := (f.pick k x).map Safe.toChoice
  stable x y e := congrArg _ (f.stable k x y e)
  prior x c e := f.prior ok x k c e

def fibers (ok : f.Fits p) : ∀ i, Fiber D i p := fun i => (f.rounds ok i).fiber

end History
end ThinMatmul.ReaderResidue
