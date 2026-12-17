import ThinMatmul.WindowSchedule

/-!
# The decisions seen by a column

Fix the decisions at an input column. Corrections may change the
current digit, but they cannot change a decision at this or any
earlier batch. Thus the adaptive product agrees column by column
with the product in which all decisions have been fixed in advance.
-/
namespace ThinMatmul.BlockVariance.Reader
open Lean.Grind WindowShear SpareCopies
universe u
variable {K : Type u} [CommRing K] {N : Nat} {l : List (Reader K N)} {a : Reader K N}
local instance (a : Reader K N) : DecidableEq (Sigma (Window.Point a.shape)) := a.eq

namespace Cursor
variable (i : Cursor a l) (d : Word l → Split a)

theorem linear : Linear (i.action d).full := by
  constructor
  · intro x y; funext z
    exact congrFun ((d (coordLabels (roots l) z)).linear.add (x ∘ i.put z)
      (y ∘ i.put z)) (i.read z)
  · intro r x; funext z
    exact congrFun ((d (coordLabels (roots l) z)).linear.mul r (x ∘ i.put z)) (i.read z)

theorem predecessor (k : Fin a.m) (hk : ∀ q, (d q).k = k)
    (v : Vec K (Space l)) (z : Space l) (nz : (i.action d).full v z ≠ 0) :
    ∃ x : Local a, i.Agrees k (coordLabels (roots l) z) x.1 ∧ v (i.put z x) ≠ 0 := by
  let q := coordLabels (roots l) z
  let rows := (ReaderResidue.parts a.shape).schedule a.D.schedule
  let near := rows.entries.filter fun x => decide (i.Agrees k q x.1)
  have reads : Window.Local (d q).map (i.read z) near := by
    apply Window.local_of_entries rows _ (d q).linear
    intro x h
    have stay := ((d q).routed _ _ h).1
    rw [hk,i.read_label] at stay
    exact List.mem_filter.mpr ⟨rows.covers x,decide_eq_true stay⟩
  apply Classical.byContradiction
  intro h
  have blank : ∀ x ∈ near, (v ∘ i.put z) x = 0 := by
    intro x hx
    exact Classical.byContradiction fun ne => h ⟨x,of_decide_eq_true
      (List.mem_filter.mp hx).2,ne⟩
  exact nz ((reads _ (fun _ => 0) blank).trans (congrFun (d q).linear.zero _))

end Cursor

namespace Control
variable (c : Control l) (q : Word l)

def fixed (e : Event l) := (e.atRoot.action (fun _ => c.select e q)).full
def frozen (w : List (Event l)) := Window.compose (w.map (c.fixed q))

def Consistent (v : Vec K (Space l)) (f : Event l) :=
  ∀ z, v z ≠ 0 → c.select f (coordLabels (roots l) z) = c.select f q

theorem product_linear (w : List (Event l)) : Linear (c.product w) := by
  induction w with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | cons e w ih => exact (e.atRoot.linear (c.select e)).comp ih

theorem preserve (e f : Event l) (early : c.time f ≤ c.time e)
    (v : Vec K (Space l)) (h : c.Consistent q v f) :
    c.Consistent q ((c.action e).full v) f := by
  intro z nz
  obtain ⟨x,agree,n⟩ := e.atRoot.predecessor (c.select e) _ (c.on_digit e) v z nz
  have eq := h _ n
  rw [e.atRoot.put_label,c.stable e f early _ _ agree] at eq
  exact eq

theorem preserve_list (w : List (Event l)) (f : Event l)
    (early : ∀ e ∈ w, c.time f ≤ c.time e)
    (v : Vec K (Space l)) (h : c.Consistent q v f) :
    c.Consistent q (c.product w v) f := by
  induction w with
  | nil => exact h
  | cons e w ih =>
    exact c.preserve q e f (early e List.mem_cons_self) _
      (ih fun a ha => early a (List.mem_cons_of_mem _ ha))

private theorem fixed_one (e : Event l) (v : Vec K (Space l)) (h : c.Consistent q v e) :
    (c.action e).full v = c.fixed q e v := by
  funext z
  by_cases he : c.select e (coordLabels (roots l) z) = c.select e q
  · simp only [action,fixed,Cursor.action,he]
  have adaptive := c.preserve q e e (Nat.le_refl _) v h
  rw [show (c.action e).full v z = 0 from Classical.byContradiction fun n => he (adaptive _ n)]
  symm
  apply Classical.byContradiction
  intro n
  obtain ⟨x,agree,nz⟩ := e.atRoot.predecessor (fun _ => c.select e q) e.digit
    (fun _ => c.on_digit e q) v z n
  have eq := h _ nz
  rw [e.atRoot.put_label,c.stable e e (Nat.le_refl _) _ _ agree] at eq
  exact he eq

theorem on_trace (w : List (Event l)) (ord : c.Ordered w) (v : Vec K (Space l))
    (h : ∀ e ∈ w, c.Consistent q v e) : c.product w v = c.frozen q w v := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨early,ord⟩ := List.pairwise_cons.mp ord
    change (c.action e).full (c.product w v) = c.fixed q e (c.frozen q w v)
    rw [c.fixed_one q e _ (c.preserve_list q w e early v (h _ List.mem_cons_self)),
      ih ord (fun a ha => h a (List.mem_cons_of_mem _ ha))]

end Control
end ThinMatmul.BlockVariance.Reader
