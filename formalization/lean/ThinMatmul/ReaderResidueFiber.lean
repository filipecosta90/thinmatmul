import ThinMatmul.ReaderResiduePatch

/-!
# Active, skipped and stopped fibers

The decision to split and the size of the active rectangle depend
only on earlier digits. The embedding of that rectangle into the
current slots may differ between the labels. A skipped fiber and
every position outside the chosen rectangle retain their exact value.
-/

namespace ThinMatmul.ReaderResidue
open Lean.Grind
open ThinMatmul.SpareCopies (Op Vec Linear plus scale)
open ThinMatmul.Layer (delta)
universe u
variable {K : Type u} [CommRing K] {N m : Nat}

def Earlier (D : Digits N m) (k : Fin m) (x y : D.Labels) : Prop :=
  ∀ i : Fin m, i < k → x i = y i

instance (D : Digits N m) (k : Fin m) (x y : D.Labels) :
    Decidable (Earlier D k x y) := by unfold Earlier; infer_instance

structure Active (D : Digits N m) (k : Fin m) where
  shape : Shape N
  site : Site D k shape

structure Fiber (D : Digits N m) (k : Fin m) (p : D.Labels → Shape N) where
  pick : D.Labels → Option (Active D k)
  stable : ∀ x y, Earlier D k x y → pick x = pick y
  chart : ∀ x a, pick x = some a → Chart a.shape.Point (p x).Point

namespace Fiber
variable {D : Digits N m} {k : Fin m} {p : D.Labels → Shape N}
    (f : Fiber D k p)

abbrev Space (p : D.Labels → Shape N) := Sigma (Window.Point p)

def gather (x : D.Labels) (a : Active D k) (e : f.pick x = some a)
    (v : Vec K (Space p)) (z : Site.Place D a.shape) : K :=
  if earlier : Earlier D k x z.1 then
    v ⟨z.1,(f.chart z.1 a ((f.stable x z.1 earlier).symm.trans e)).put z.2⟩
  else 0

theorem gather_here (x : D.Labels) (a : Active D k) (e : f.pick x = some a)
    (v : Vec K (Space p)) (j : a.shape.Point) :
    f.gather x a e v ⟨x,j⟩ = v ⟨x,(f.chart x a e).put j⟩ := by
  simp [gather,Earlier]

theorem gather_changed (x : D.Labels) (a : Active D k) (e : f.pick x = some a)
    (v : Vec K (Space p)) (z : Site.Place D a.shape)
    (other : ∀ i, i ≠ k → z.1 i = x i) :
    ∃ h : f.pick z.1 = some a,
      f.gather x a e v z = v ⟨z.1,(f.chart z.1 a h).put z.2⟩ := by
  have he : Earlier D k x z.1 := fun i hi => (other i (by omega)).symm
  exact ⟨(f.stable _ _ he).symm.trans e,dite_eq_left he⟩

theorem gather_linear (x : D.Labels) (a : Active D k) (e : f.pick x = some a) :
    Linear (f.gather (K := K) x a e) := by
  constructor
  · intro v w; funext z
    simp only [gather,plus]
    split <;> grind
  · intro c v; funext z
    simp only [gather,scale]
    split <;> grind

def diag (K : Type u) [CommRing K] : Window.Diagonal K (Window.Point p) :=
  fun x => match e : f.pick x with
    | none => Window.unit K (Window.Point p) x
    | some a => (f.chart x a e).lift (a.site.diag K x)

def spill (v : Vec K (Space p)) (z : Space p) : K :=
  match e : f.pick z.1 with
  | none => 0
  | some a =>
    match (f.chart z.1 a e).get z.2 with
    | none => 0
    | some j => a.site.spill (f.gather z.1 a e v) ⟨z.1,j⟩

theorem diag_pick (x : D.Labels) (a : Active D k) (e : f.pick x = some a) :
    f.diag K x = (f.chart x a e).lift (a.site.diag K x) := by
  unfold diag
  split
  · grind
  · rename_i b eb
    have h := Option.some.inj (e.symm.trans eb)
    subst b
    rfl

theorem diag_none (x : D.Labels) (e : f.pick x = none) :
    f.diag K x = Window.unit K (Window.Point p) x := by
  unfold diag
  split
  · rfl
  · grind

theorem spill_pick (v : Vec K (Space p)) (z : Space p) (a : Active D k)
    (e : f.pick z.1 = some a) :
    f.spill v z = ((f.chart z.1 a e).get z.2).elim 0
      (fun j => a.site.spill (f.gather z.1 a e v) ⟨z.1,j⟩) := by
  unfold spill
  split
  · grind
  · rename_i b eb
    have h := Option.some.inj (e.symm.trans eb)
    subst b
    cases (f.chart z.1 a e).get z.2 <;> rfl

theorem spill_none (v : Vec K (Space p)) (z : Space p) (e : f.pick z.1 = none) :
    f.spill v z = 0 := by
  unfold spill
  split
  · rfl
  · grind

theorem spill_linear : Linear (f.spill (K := K)) := by
  constructor
  · intro x y; funext z
    simp only [plus]
    cases e : f.pick z.1 with
    | none => simp only [f.spill_none _ z e,AddCommMonoid.zero_add]
    | some a =>
      simp only [f.spill_pick _ z a e,(f.gather_linear _ _ _).add,a.site.spill_linear.add]
      cases (f.chart z.1 a e).get z.2 <;> simp [plus,AddCommMonoid.zero_add]
  · intro c x; funext z
    simp only [scale]
    cases e : f.pick z.1 with
    | none => simp only [f.spill_none _ z e,Semiring.mul_zero]
    | some a =>
      simp only [f.spill_pick _ z a e,(f.gather_linear _ _ _).mul,a.site.spill_linear.mul]
      cases (f.chart z.1 a e).get z.2 <;> simp [scale,Semiring.mul_zero]

theorem spill_support (z i : Space p) (nz : f.spill (delta (K := K) i) z ≠ 0) :
    i.1 ≠ z.1 ∧ Window.Routed D k z.1 i.1 := by
  cases e : f.pick z.1 with
  | none => exact False.elim (nz (f.spill_none _ z e))
  | some a =>
    rw [f.spill_pick _ z a e] at nz
    cases c : (f.chart z.1 a e).get z.2 with
    | none => rw [c] at nz; contradiction
    | some j =>
      rw [c] at nz
      let y : Site.Place D a.shape := ⟨z.1,j⟩
      change a.site.spill (f.gather z.1 a e (delta (K := K) i)) y ≠ 0 at nz
      unfold Site.spill at nz
      split at nz
      · rename_i h
        have hit : i.1 = a.site.sourceLabel y := by
          by_cases b : i.1 = a.site.sourceLabel y
          · exact b
          have zero : (fun u => f.gather z.1 a e (delta (K := K) i)
              (a.site.source y u)) = (fun _ => 0) := by
            funext u
            unfold gather
            split
            · apply ite_eq_right
              intro eq
              have same := congrArg Sigma.fst eq.symm
              exact b same
            · rfl
          rw [zero,(off_linear (D.pos k) (D.second k)).zero] at nz
          contradiction
        rw [hit]
        exact ⟨a.site.source_differs y h,a.site.source_routed y h⟩
      · contradiction

def action : Op K (Space p) :=
  fun x => plus ((Window.onParts (f.diag K)).f x) (f.spill x)

theorem action_linear : Linear (f.action (K := K)) := by
  constructor
  · intro x y
    simp only [action,(Window.onParts _).lf.add,f.spill_linear.add]
    funext z
    simp only [plus]
    grind
  · intro c x
    simp only [action,(Window.onParts _).lf.mul,f.spill_linear.mul]
    funext z
    simp only [plus,scale]
    grind

theorem agrees (z i : Space p) (e : i.1 = z.1) :
    f.action (delta (K := K) i) z = (Window.onParts (f.diag K)).f (delta i) z := by
  have zero : f.spill (delta (K := K) i) z = 0 := by
    by_cases h : f.spill (delta (K := K) i) z = 0
    · exact h
    · exact False.elim ((f.spill_support z i h).1 e)
  exact (congrArg (_ + ·) zero).trans (Semiring.add_zero _)

theorem routed (z i : Space p) (nz : f.action (delta (K := K) i) z ≠ 0) :
    Window.Routed D k z.1 i.1 := by
  by_cases hit : i.1 = z.1
  · rw [hit]; exact ⟨fun _ _ => rfl,.inl rfl⟩
  have outside : Window.part (delta (K := K) i) z.1 = (fun _ => 0) := by
    funext j
    apply ite_eq_right
    intro e
    have eq := congrArg Sigma.fst e.symm
    exact hit eq
  have zero : (Window.onParts (f.diag K)).f (delta i) z = 0 := by
    change (f.diag K z.1).f (Window.part (delta i) z.1) z.2 = 0
    rw [outside,(f.diag K z.1).lf.zero]
  unfold action plus at nz
  rw [zero,AddCommMonoid.zero_add] at nz
  exact (f.spill_support _ _ nz).2

def split (K : Type u) [CommRing K] : Window.Split (D := D) K p :=
  ⟨k,f.action,f.action_linear,f.diag K,f.agrees,f.routed⟩

theorem skipped (v : Vec K (Space p)) (x : D.Labels) (e : f.pick x = none)
    (j : (p x).Point) :
    (f.split K).map v ⟨x,j⟩ = v ⟨x,j⟩ := by
  change (f.diag K x).f (Window.part v x) j + f.spill v ⟨x,j⟩ = _
  rw [f.diag_none _ e,f.spill_none _ _ e,Semiring.add_zero]
  rfl

theorem idle (v : Vec K (Space p)) (x : D.Labels) (a : Active D k) (e : f.pick x = some a)
    (j : (p x).Point) (miss : (f.chart x a e).get j = none) :
    (f.split K).map v ⟨x,j⟩ = v ⟨x,j⟩ := by
  change (f.diag K x).f (Window.part v x) j + f.spill v ⟨x,j⟩ = _
  rw [f.diag_pick _ a e,f.spill_pick _ _ a e]
  change (f.chart x a e).extend _ _ j + ((f.chart x a e).get j).elim _ _ = _
  rw [Chart.idle _ _ _ _ miss,miss]
  exact Semiring.add_zero _

theorem active (v : Vec K (Space p)) (x : D.Labels) (a : Active D k) (e : f.pick x = some a)
    (j : a.shape.Point) :
    (f.split K).map v ⟨x,(f.chart x a e).put j⟩ =
      (a.site.split K).map (f.gather x a e v) ⟨x,j⟩ := by
  let c := f.chart x a e
  change (f.diag K x).f (Window.part v x) (c.put j) + f.spill v ⟨x,c.put j⟩ = _
  rw [f.diag_pick _ a e,f.spill_pick _ _ a e]
  change c.extend _ _ (c.put j) + (c.get (c.put j)).elim _ _ = _
  rw [c.active,c.left]
  have eq : c.take (Window.part v x) = Window.part (f.gather x a e v) x :=
    funext fun i => (f.gather_here x a e v i).symm
  rw [eq]
  rfl

end Fiber
end ThinMatmul.ReaderResidue
