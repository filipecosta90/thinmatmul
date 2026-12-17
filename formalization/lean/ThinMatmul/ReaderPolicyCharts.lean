import ThinMatmul.ReaderPolicyExact

/-!
# Compatibility of the live charts at successive digits

Truncating the local plan after the selected digit guarantees causal
selectors. Its chart up to and including that digit coincides with
the chart in every longer plan. In particular, once a physical slot
falls in a rounding remainder it stays idle for this whole window.
-/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind BlockVariance BlockVariance.Reader ReaderResidue
open ThinMatmul.SpareCopies (Vec)
universe u
variable {N m : Nat} {D : Digits N m} {p : D.Labels → Shape N}

structure Snapshot (base : Shape N) where
  now : Shape N
  chart : Chart now.Point base.Point

namespace Snapshot
variable {b : Shape N}

def step (z : Snapshot b) (c : Option (Change N))
    (fits : ∀ u, c = some u → u.before = z.now) : Snapshot b :=
  ⟨c.elim z.now Change.after,(Change.one z.now c fits).thenDo z.chart⟩

theorem step_eq {z z' : Snapshot b} {c c' : Option (Change N)}
    (fit : ∀ u, c = some u → u.before = z.now)
    (fit' : ∀ u, c' = some u → u.before = z'.now)
    (e : z = z') (same : c = c') : z.step c fit = z'.step c' fit' := by
  subst z' c'; rfl

def atTime (f : History D) (ok : f.Fits p) (x : D.Labels) (t : Nat) :
    Snapshot (p x) :=
  ⟨f.current p x t,f.coordinates ok x t⟩

theorem succ (f : History D) (ok : f.Fits p) (x : D.Labels) (t : Nat) :
    atTime f ok x (t+1) = (atTime f ok x t).step (f.plan x t) (f.fits_plan ok x t) := rfl

theorem agree (f g : History D) (ok : f.Fits p) (ok' : g.Fits p)
    (x : D.Labels) (t : Nat) (e : ∀ k : Fin m, k.val < t → f.pick k x = g.pick k x) :
    atTime f ok x t = atTime g ok' x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [succ,succ]
    apply step_eq _ _ (ih (fun j hj => e j (by omega)))
    unfold History.plan
    split
    · rename_i h
      rw [e ⟨t,h⟩ (by simp)]
    · rfl

def Miss (z : Snapshot b) (j : b.Point) := z.chart.get j = none

theorem stays (f : History D) (ok : f.Fits p) (x : D.Labels) (t u : Nat)
    (j : (p x).Point) (h : (atTime f ok x t).Miss j) (le : t ≤ u) :
    (atTime f ok x u).Miss j := by
  induction le with
  | refl => exact h
  | step _ ih =>
    rw [succ]
    unfold Miss at *
    simp only [step,Chart.thenDo,ih,Option.bind_none]

theorem prior (f : History D) (ok : f.Fits p) (x : D.Labels)
    (k : Fin m) (c : Safe D k) (e : f.pick k x = some c) :
    (f.rounds ok k).prior x c.toChoice (congrArg (Option.map Safe.toChoice) e) =
      (Change.matchBase _ _ (ok k x c e)).thenDo (f.coordinates ok x k.val) := by
  unfold History.rounds
  dsimp only
  unfold History.prior
  split
  · grind
  · rename_i d eq
    obtain rfl := Option.some.inj (eq.symm.trans e)
    rfl

theorem selected (f : History D) (ok : f.Fits p) (x : D.Labels)
    (k : Fin m) (c : Safe D k) (e : f.pick k x = some c) :
    atTime f ok x (k.val+1) =
      ⟨c.child (x k).fst,(c.chart (x k).fst).thenDo
        ((f.rounds ok k).prior x c.toChoice (congrArg (Option.map Safe.toChoice) e))⟩ := by
  rw [succ,prior _ _ _ _ _ e]
  have h : f.plan x k.val = some (History.change x k c) := by
    simp [History.plan,e]
  have fit : ∀ u, some (History.change x k c) = some u →
      u.before = (atTime f ok x k.val).now := by
    intro u hu
    rw [← Option.some.inj hu]
    exact ok k x c e
  refine (step_eq (f.fits_plan ok x k.val) fit rfl h).trans ?_
  change Snapshot.mk (c.child (x k).fst)
    (((c.chart (x k).fst).thenDo (Change.matchBase _ _ (ok k x c e))).thenDo
      (f.coordinates ok x k.val)) = _
  congr 1
  simp only [Chart.thenDo,Option.bind_assoc]

theorem tail (f : History D) (ok : f.Fits p) (x : D.Labels)
    (k : Fin m) (c : Safe D k) (e : f.pick k x = some c) (j : c.base.Point)
    (idle : ReaderSwap.rounded (D.second k) (D.n k) c.toChoice.activeSize ≤ c.toChoice.axis j) :
    (atTime f ok x (k.val+1)).Miss
      (((f.rounds ok k).prior x c.toChoice (congrArg (Option.map Safe.toChoice) e)).put j) := by
  rw [selected _ _ _ _ _ e]
  simp only [Miss,Chart.thenDo,Chart.left,Option.bind_some,c.tail_inactive _ _ idle]

theorem idle (f : History D) (ok : f.Fits p) (x : D.Labels)
    (k : Fin m) (j : (p x).Point) (miss : (atTime f ok x k.val).Miss j)
    {K : Type u} [CommRing K] (v : Vec K (Fiber.Space p)) :
    ((f.rounds ok k).split K).map v ⟨x,j⟩ = v ⟨x,j⟩ := by
  cases e : f.pick k x with
  | none => exact (f.rounds ok k).skipped _ _ (congrArg (Option.map Safe.toChoice) e) _
  | some c =>
    let r := f.rounds ok k
    have h : r.select x = some c.toChoice := congrArg (Option.map Safe.toChoice) e
    apply r.fiber.idle v x c.toChoice.active (r.pick _ _ h)
    rw [r.chart_eq _ _ h,prior _ _ _ _ _ e]
    change (f.coordinates ok x k.val).get j = none at miss
    simp only [Chart.thenDo,miss,Option.bind_none]

end Snapshot
end ThinMatmul.ReaderPolicy

namespace ThinMatmul.ReaderPolicy.Setup
open Lean.Grind BlockVariance BlockVariance.Reader ReaderResidue
open ThinMatmul.SpareCopies (Vec)
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a : Reader K N} (s : Setup l)

/-- A common local chart for the whole window, independent of which
step is currently being implemented. -/
def full (i : Cursor a l) (q : Word l) : History a.D where
  pick j x := s.pick i j (i.replace q x)
  stable j x y e := s.prefix_pick i j (s.layout.before_local i j q x y e)

theorem restriction (i : Cursor a l) (k : Fin a.m) (q : Word l)
    (j : Fin a.m) (x : a.D.Labels) (le : j ≤ k) :
    (s.history i k q).pick j x = (s.full i q).pick j x :=
  ite_eq_left le

theorem full_fits (i : Cursor a l) (q : Word l) : (s.full i q).Fits a.shape := by
  intro j x c e
  have h : (s.history i j q).pick j x = some c :=
    (s.restriction i j q j x (by omega)).trans e
  have eq : (s.history i j q).current a.shape x j.val =
      (s.full i q).current a.shape x j.val := by
    unfold History.current
    suffices aux : ∀ n ≤ j.val, Change.shape (a.shape x) ((s.history i j q).plan x) n =
        Change.shape (a.shape x) ((s.full i q).plan x) n from aux _ (Nat.le_refl _)
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro le
      rw [Change.shape,Change.shape,ih (by omega)]
      unfold History.plan
      simp only [dite_eq_left (show n < a.m by omega)]
      rw [s.restriction i j q ⟨n,by omega⟩ x (by show n ≤ j.val; omega)]
  exact (s.fits i j q j x c h).trans eq

def snapshot (i : Cursor a l) (q : Word l) (t : Nat) :
    Snapshot (a.shape (i.label q)) :=
  Snapshot.atTime (s.full i q) (s.full_fits i q) (i.label q) t

theorem chart_eq (i : Cursor a l) (k : Fin a.m) (q : Word l) (t : Nat)
    (le : t ≤ k.val+1) :
    Snapshot.atTime (s.history i k q) (s.fits i k q) (i.label q) t = s.snapshot i q t :=
  Snapshot.agree _ _ _ _ _ _ (fun j hj => s.restriction i k q j _ (by omega))

theorem chart_now (i : Cursor a l) (k : Fin a.m) (q : Word l) (t : Nat)
    (le : t ≤ k.val+1) :
    (s.snapshot i q t).now = s.current i q t := by
  rw [← s.chart_eq i k q t le]
  have h := s.history_current i k q (i.label q) t le
  rw [Cursor.replace_label] at h
  exact h

theorem chart_step (i : Cursor a l) (k : Fin a.m) (q : Word l)
    (c : Safe a.D k) (h : s.pick i k q = some c) :
    s.snapshot i q (k.val+1) =
      ⟨c.child (i.label q k).fst,(c.chart (i.label q k).fst).thenDo
        ((s.rounds i k q).prior (i.label q) c.toChoice (s.selected i k q c h))⟩ := by
  have e : (s.history i k q).pick k (i.label q) = some c := by
    simp [history,h]
  rw [← s.chart_eq i k q _ (Nat.le_refl _)]
  exact Snapshot.selected _ _ _ _ _ e

theorem outside (i : Cursor a l) (k : Fin a.m) (q : Word l)
    (j : (a.shape (i.label q)).Point) (miss : (s.snapshot i q k.val).Miss j)
    (v : Vec K (Local a)) :
    @Window.Split.map K _ N a.m a.D a.shape a.eq (s.select i k q) v ⟨i.label q,j⟩ =
      v ⟨i.label q,j⟩ := by
  rw [← s.chart_eq i k q _ (by omega)] at miss
  exact Snapshot.idle _ _ _ k j miss v

/-- A rounded-out physical position retains its value at every later
digit on this root. This does not remove any bits from the policy. -/
theorem tail_all (i : Cursor a l) (k : Fin a.m) (q : Word l) (c : Safe a.D k)
    (h : s.pick i k q = some c) (j : c.base.Point)
    (tail : ReaderSwap.rounded (a.D.second k) (a.D.n k) c.toChoice.activeSize ≤
      c.toChoice.axis j) (t : Fin a.m) (le : k ≤ t) (v : Vec K (Local a)) :
    let z := (s.rounds i k q).prior (i.label q) c.toChoice (s.selected i k q c h)
    @Window.Split.map K _ N a.m a.D a.shape a.eq (s.select i t q) v ⟨i.label q,z.put j⟩ =
      v ⟨i.label q,z.put j⟩ := by
  by_cases e : k = t
  · subst t; exact s.tail_slot i k q c h v j tail
  · apply s.outside
    refine Snapshot.stays (s.full i q) (s.full_fits i q) _ (k.val+1) _ _ ?_ (by omega)
    change (s.snapshot i q (k.val+1)).Miss _
    rw [s.chart_step i k q c h]
    simp only [Snapshot.Miss,Chart.thenDo,Chart.left,Option.bind_some,c.tail_inactive _ _ tail]

end ThinMatmul.ReaderPolicy.Setup
