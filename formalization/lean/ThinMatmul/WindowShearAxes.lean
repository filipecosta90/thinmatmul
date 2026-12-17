import ThinMatmul.WindowShearChoice

/-!
# Execution with one fixed matrix choice

The reserved digits have the same placement for every choice. The
composition of the eight passes is the tensor of the local maps on
each live copy and gives zero on every padded copy.
-/
namespace ThinMatmul.WindowShear
open Lean.Grind ThinMatmul.SpareCopies
open ThinMatmul.Layer (Wire)
universe u
variable {K : Type u} [CommRing K] {P : Nat}
    (h p : Nat) (l : List (Root K P)) (D : Matrices l)

theorem selected_swaps :
    Wire.eval (Wire.swaps h p (factors l)) = selectedAxes (swapAxis h p) l D := by
  rw [Wire.swaps_eq]
  induction l with
  | nil => rfl
  | cons a l ih =>
    change kron (swapAxis h p a.factor) (axes (swapAxis h p) (factors l)) = _
    rw [ih]
    rfl

theorem selected_pads :
    Wire.eval (Wire.pads h (factors l)) = selectedAxes (padding h) l D := by
  rw [Wire.pads_eq]
  induction l with
  | nil => rfl
  | cons a l ih =>
    change kron (padding h a.factor) (axes (padding h) (factors l)) = _
    rw [ih]
    rfl

def selectedRound : Op K (Cells (h+1) l) :=
  selectedAxes (upperAxis h p 1) l D ∘ selectedAxes (lowerAxis h p 1) l D ∘
    selectedAxes (upperAxis h p 1) l D ∘ selectedAxes (swapAxis h p) l D

theorem selected_round :
    selectedRound h p l D = selectedAxes (h:=h+1) (k:=h+1)
      (fun a => clearedMatching a.A p 1) l D := by
  have hu : ∀ a, Linear (upperAxis h p (1:K) a) := fun a =>
    (scale_linear _).comp (upper_linear a.A p)
  have hl : ∀ a, Linear (lowerAxis h p (1:K) a) := fun a =>
    (scale_linear _).comp (lower_linear a.A p)
  have hs : ∀ a, Linear (swapAxis (K:=K) h p a) := fun _ => swap_linear p
  unfold selectedRound
  rw [selected_comp _ _ hu hs,
    selected_comp _ _ hl (fun a => (hu a).comp (hs a)),
    selected_comp _ _ hu (fun a => (hl a).comp ((hu a).comp (hs a)))]
  rfl

def selectedLayers : Op K (Cells (h+1) l) :=
  selectedRound h 1 l D ∘ selectedRound h 0 l D

theorem selected_layers : selectedLayers h l D =
    selectedAxes (h:=h+1) (k:=h+1) (fun a => cleared a.A h 1) l D := by
  rw [selectedLayers,selected_round,selected_round,
    selected_comp _ _ (fun a => cleared_linear a.A h 1 1) (fun a => cleared_linear a.A h 0 1)]
  rfl

theorem selected_action (v : Vec K (Cells h l)) :
    selectedLayers h l D (Wire.eval (Wire.pads h (factors l)) v) =
      Wire.eval (Wire.pads h (factors l)) (selectedAxes (active h) l D v) := by
  have hp : ∀ a, Linear (padding (K:=K) h a) := fun _ => pad_linear
  have ha : ∀ a, Linear (active (K:=K) h a) := fun a => repeat_linear a.A.lf
  have hc : ∀ a : Factor K, Linear (cleared a.A h 1) := fun a =>
    (cleared_linear a.A h 1 1).comp (cleared_linear a.A h 0 1)
  rw [selected_layers,selected_pads h l D]
  suffices eq : selectedAxes (h:=h+1) (k:=h+1) (fun a => cleared a.A h 1) l D ∘
      selectedAxes (padding h) l D = selectedAxes (padding h) l D ∘
        selectedAxes (active h) l D from congrFun eq v
  rw [selected_comp _ _ hc hp,selected_comp _ _ hp ha]
  apply congrArg (fun op : Axis K h (h+1) => selectedAxes op l D)
  funext a x s
  simp only [Function.comp_apply,padding,active,cleared_factor,scale]
  grind

theorem selected_copies (v : Vec K (Cells h l)) :
    let f := factors l
    let y := selectedLayers h l D (Wire.eval (Wire.pads h f) v)
    (∀ j, readCopy (h+1) f (widen h (digits f) j) y =
      selectedTensor l D (readCopy h f j v)) ∧
    (∀ j, spare h (digits f) j → readCopy (h+1) f j y = (fun _ => 0)) := by
  dsimp only
  rw [selected_action,Wire.pads_eq]
  exact ⟨fun j => (padding_copy _ j _).trans (selected_copy l D j v),
    fun j hj => spare_zero _ j hj _⟩

end ThinMatmul.WindowShear
