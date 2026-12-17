import ThinMatmul.WindowShearLift

/-!
# Choosing a tuple of local matrices

Keep the same coordinate system while choosing different matrices.
A choice per occurrence allows two equal roots at different positions
to receive different transformations.
-/
namespace ThinMatmul.WindowShear
open Lean.Grind ThinMatmul.SpareCopies
open ThinMatmul.Layer (Bias Step Full Program Wire)
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [CommRing A] [LE A] {P : Nat}

def Matrices : List (Root K P) → Type u
  | [] => PUnit
  | a::l => Window.Diagonal K a.I × Matrices l

def originals : (l : List (Root K P)) → Matrices l
  | [] => PUnit.unit
  | a::l => (a.matrix,originals l)

def selectedTensor : (l : List (Root K P)) → Matrices l → Op K (Coords l)
  | [], _ => id
  | _::l, D => kron (Window.onParts D.1).f (selectedTensor l D.2)

def coordLabels : (l : List (Root K P)) → Coords l → Labels l
  | [], _ => ()
  | _::l, z => (z.1.1,coordLabels l z.2)

def varyTensor (l : List (Root K P)) (D : Labels l → Matrices l) : Op K (Coords l) :=
  fun v z => selectedTensor l (D (coordLabels l z)) v z

theorem labels_at (h : Nat) (l : List (Root K P)) (j : Address h l) (z : Coords l) :
    observe h l (position h (factors l) j z) = coordLabels l z := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (fun x => (z.1.1,x)) (ih j.2 z.2)

theorem labels_unpack (h : Nat) (l : List (Root K P)) (z : Cells h l) :
    coordLabels l (unpack h (factors l) z).2 = observe h l z := by
  rw [← labels_at h l (unpack h (factors l) z).1,position_unpack]

theorem original_tensor (l : List (Root K P)) :
    selectedTensor l (originals l) = tensor (factors l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change kron a.factor.A.f (selectedTensor l (originals l)) = _
    rw [ih]
    rfl

section Axes
variable {h k m : Nat}

def selectedAxes (f : Axis K h k) :
    (l : List (Root K P)) → Matrices l → Vec K (Cells h l) → Vec K (Cells k l)
  | [], _ => id
  | a::l, D => kron (f ({a with matrix := D.1}).factor) (selectedAxes f l D.2)

theorem selected_linear (f : Axis K h k) (hf : ∀ a, Linear (f a))
    (l : List (Root K P)) (D : Matrices l) : Linear (selectedAxes f l D) := by
  induction l with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | cons a l ih => exact kron_linear (hf _) (ih D.2)

theorem selected_comp (g : Axis K k m) (f : Axis K h k)
    (hg : ∀ a, Linear (g a)) (hf : ∀ a, Linear (f a))
    (l : List (Root K P)) (D : Matrices l) :
    selectedAxes g l D ∘ selectedAxes f l D =
      selectedAxes (h:=h) (k:=m) (fun a => g a ∘ f a) l D := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    let b := ({a with matrix := D.1}).factor
    change kron (g b) (selectedAxes g l D.2) ∘ kron (f b) (selectedAxes f l D.2) = _
    rw [kron_comp (hf b) (selected_linear g hg l D.2) ((Schedule.fin h).pair b.rows),ih]
    rfl

theorem selected_copy (l : List (Root K P)) (D : Matrices l)
    (j : Address h l) (v : Vec K (Cells h l)) :
    readCopy h (factors l) j (selectedAxes (active h) l D v) =
      selectedTensor l D (readCopy h (factors l) j v) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext z
    exact congrArg (fun x => (Window.onParts D.1).f x z.1)
      (funext fun r => congrFun (ih D.2 j.2 (fun y => v ((j.1,r),y))) z.2)

end Axes

variable (bias : Bias A) (h p : Nat) (dir : Bool) (l : List (Root K P)) (D : Matrices l)

def selected : (l : List (Root K P)) → Matrices l → Full K (Cells (h+1) l) A P
  | [], _ => Full.unit
  | a::l, D => Full.product bias (({a with matrix := D.1}).axis h p 1 dir) (selected l D.2)

theorem selected_run :
    (selected bias h p dir l D).toBlock.run =
      selectedAxes (if dir then upperAxis h p 1 else lowerAxis h p 1) l D := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    let b := {a with matrix := D.1}
    change (Full.product bias (b.axis h p 1 dir) (selected bias h p dir l D.2)).toBlock.run =
      kron ((if dir then upperAxis h p 1 else lowerAxis h p 1) b.factor) _
    rw [Full.run_product, Root.axis_eval, ih]

theorem selected_length : (selected bias h p dir l D).steps.length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    let b := {a with matrix := D.1}
    change ((selected bias h p dir l D.2).steps.map (Full.inner (S := Slots h b.factor.idx)) ++
      [Full.outer (b.axis h p 1 dir).step]).length = l.length+1
    rw [List.length_append,List.length_map,ih]; rfl

theorem selected_grade : (selected bias h p dir l D).grade = (shear bias h p 1 dir l).grade := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    let b := {a with matrix := D.1}
    have src : (b.axis h p 1 dir).source = (a.axis h p 1 dir).source := by
      funext z
      exact (b.source _ _ _ _ z).trans (a.source _ _ _ _ z).symm
    have dig : Full.digit bias (b.axis h p 1 dir) = Full.digit bias (a.axis h p 1 dir) := by
      have e : (b.axis h p 1 dir).rows.entries.map (b.axis h p 1 dir).source =
          (a.axis h p 1 dir).rows.entries.map (a.axis h p 1 dir).source := by
        rw [src]
        rfl
      exact congrArg (fun flags => GradedMoments.Digit.mk (bias.bit flags) flags (bias.balance flags)) e
    funext z
    change (selected bias h p dir l D.2).grade z.2 +
        GradedMoments.values (Full.digit bias (b.axis h p 1 dir)) ((b.axis h p 1 dir).source z.1) =
      (shear bias h p 1 dir l).grade z.2 +
        GradedMoments.values (Full.digit bias (a.axis h p 1 dir)) ((a.axis h p 1 dir).source z.1)
    erw [ih,dig,src]

theorem selected_fixed (f : Step K (Cells (h+1) l) P)
    (hf : f ∈ (selected bias h p dir l D).steps) :
    Fixed (observe (h+1) l) f := by
  induction l with
  | nil => cases hf
  | cons a l ih =>
    let b := {a with matrix := D.1}
    let s : Slots h b.factor.idx → b.X := fun z => z.2.1
    change f ∈ (selected bias h p dir l D.2).steps.map
      (Full.inner (S := Slots h b.factor.idx)) ++ [Full.outer (b.axis h p 1 dir).step] at hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      exact inner_fixed s (observe (h+1) l) (ih D.2 g hg)
    · obtain rfl := List.mem_singleton.mp hf
      apply outer_fixed s (observe (h+1) l)
      exact fun z => ⟨congrArg s ((b.axis h p 1 dir).main z),b.same_label h p 1 dir z⟩

end ThinMatmul.WindowShear
