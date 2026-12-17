import ThinMatmul.WindowDigit

/-!
# Restricting a window move to a closed set of labels

A slice fixes all but the label coordinates at which the current move
can read predecessors. The surrounding program may still act on all
the labels. We need only the restricted move for a given row.
-/
namespace ThinMatmul.Window
open Lean.Grind ThinMatmul.SpareCopies
universe u
variable {X : Type} {I : X → Type} {P Q : Nat} {K : Type u} [CommRing K]

namespace Slice
variable (keep : X → Prop) [DecidablePred keep]

abbrev At (keep : X → Prop) (I : X → Type) := fun x : Subtype keep => I x.val

def names (s : Schedule X) : Schedule (Subtype keep) where
  entries := (s.entries.filter fun x => decide (keep x)).attach.map fun x =>
    ⟨x.val,by have e := List.mem_filter.mp x.property; exact _root_.of_decide_eq_true e.2⟩
  covers x := by
    have h : x.val ∈ s.entries.filter (fun i => decide (keep i)) :=
      List.mem_filter.mpr ⟨s.covers _,decide_eq_true x.property⟩
    exact List.mem_map.mpr ⟨⟨x.val,h⟩,List.mem_attach _ _,rfl⟩

def parts (p : Parts I P) : Parts (At keep I) P :=
  ⟨fun x => p.rows x.val,fun x => p.small x.val⟩

def embed (z : Sigma (At keep I)) : Sigma I := ⟨z.1.val,z.2⟩

def extend (v : Vec K (Sigma (At keep I))) : Vec K (Sigma I) :=
  fun z => if h : keep z.1 then v ⟨⟨z.1,h⟩,z.2⟩ else 0

theorem linear : Linear (extend (K := K) (I := I) keep) := by
  constructor
  · intro v w
    funext i
    simp only [plus,extend]
    split <;> simp [Semiring.add_zero]
  · intro c v
    funext i
    simp only [scale,extend]
    split <;> simp [Semiring.mul_zero]

theorem at_label (v : Vec K (Sigma (At keep I))) (x : X) (h : keep x) :
    part (extend keep v) x = part v ⟨x,h⟩ := by
  funext i
  simp [part,extend,h]

variable (m : Move K I Q)

def Closed (keep : X → Prop) (m : Move K I Q) :=
  ∀ x, keep x → ∀ y ∈ m.near x, keep y

variable (ok : Closed keep m)

def near (x : Subtype keep) : List (Subtype keep) :=
  (m.near x.val).attach.map (fun y => ⟨y.val,ok x.val x.property _ y.property⟩)

omit [DecidablePred keep] in
theorem mem (x y : Subtype keep) : y ∈ near keep m ok x ↔ y.val ∈ m.near x.val := by
  constructor
  · intro e
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp e
    exact z.property
  · intro e
    exact List.mem_map.mpr ⟨⟨y.val,e⟩,List.mem_attach _ _,rfl⟩

def move : Move K (At keep I) Q where
  diag x := m.diag x.val
  spill v := m.spill (extend keep v) ∘ embed keep
  linear := by
    have e := m.linear.comp (linear (I:=I) (K:=K) keep)
    exact ⟨fun a b => funext fun i => congrFun (e.add a b) (embed keep i),
      fun c a => funext fun i => congrFun (e.mul c a) (embed keep i)⟩
  near := near keep m ok
  short x := by
    rw [near,List.length_map,List.length_attach]
    exact m.short x.val
  reads := by
    intro v w x agree
    apply m.reads _ _ x.val
    intro y hy
    have h := ok x.val x.property y hy
    rw [at_label keep v y h,at_label keep w y h]
    exact agree ⟨y,h⟩ ((mem keep m ok _ _).mpr hy)

theorem action (v : Vec K (Sigma I)) :
    (move keep m ok).apply (v ∘ embed keep) = m.apply v ∘ embed keep := by
  funext i
  have eq := m.reads (extend keep (v ∘ embed keep)) v i.1.val (by
    intro y hy
    rw [at_label keep _ _ (ok _ i.1.property y hy)]
    rfl)
  exact congrArg ((onParts m.diag).f v (embed keep i) + ·) (congrFun eq i.2)

end Slice
end ThinMatmul.Window
