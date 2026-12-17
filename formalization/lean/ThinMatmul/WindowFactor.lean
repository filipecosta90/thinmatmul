import ThinMatmul.WindowShearChoice
import ThinMatmul.WindowSequence

/-!
# Composing the diagonals of a window

The factor matrices may depend on the full tuple of fixed labels.
At a given output only inputs with that same tuple contribute, so
the inner diagonal uses one fixed choice on the entire fiber. This
reduces composition on arbitrary vectors to the ordinary tensor law.
-/
namespace ThinMatmul.WindowShear
open Lean.Grind ThinMatmul.SpareCopies
universe u
variable {K : Type u} [CommRing K] {P : Nat}

def tensorUnit : (l : List (Root K P)) → Matrices l
  | [] => PUnit.unit
  | a::l => (Window.unit K a.I,tensorUnit l)

def tensorAfter : (l : List (Root K P)) → Matrices l → Matrices l → Matrices l
  | [], _, _ => PUnit.unit
  | _::l, F, D => (Window.after F.1 D.1,tensorAfter l F.2 D.2)

theorem selectedTensor_linear (l : List (Root K P)) (D : Matrices l) :
    Linear (selectedTensor l D) := by
  induction l with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | cons a l ih => exact kron_linear (Window.onParts D.1).lf (ih D.2)

theorem selectedTensor_unit (l : List (Root K P)) :
    selectedTensor l (tensorUnit l) = id := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change kron (Window.onParts (Window.unit K a.I)).f (selectedTensor l (tensorUnit l)) = _
    rw [ih]
    rfl

theorem selectedTensor_comp (l : List (Root K P)) (F D : Matrices l) :
    selectedTensor l F ∘ selectedTensor l D = selectedTensor l (tensorAfter l F D) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change kron (Window.onParts F.1).f (selectedTensor l F.2) ∘
      kron (Window.onParts D.1).f (selectedTensor l D.2) = _
    rw [kron_comp (Window.onParts D.1).lf (selectedTensor_linear l F.2) a.schedule,ih]
    rfl

theorem fixed_on_fiber (l : List (Root K P)) (D : Matrices l)
    (v w : Vec K (Coords l)) (z : Coords l)
    (agree : ∀ y, coordLabels l y = coordLabels l z → v y = w y) :
    selectedTensor l D v z = selectedTensor l D w z := by
  induction l with
  | nil => exact agree z rfl
  | cons a l ih =>
    apply congrArg (fun x => (D.1 z.1.1).f x z.1.2)
    funext i
    apply ih D.2 _ _ z.2
    intro y eq
    apply agree
    exact congrArg (fun x => (z.1.1,x)) eq

theorem varyTensor_linear (l : List (Root K P)) (D : Labels l → Matrices l) :
    Linear (varyTensor l D) := by
  constructor
  · intro x y
    funext z
    exact congrFun ((selectedTensor_linear l (D (coordLabels l z))).add x y) z
  · intro c x
    funext z
    exact congrFun ((selectedTensor_linear l (D (coordLabels l z))).mul c x) z

theorem varyTensor_unit (l : List (Root K P)) :
    varyTensor l (fun _ => tensorUnit l) = id := by
  funext v z
  rw [varyTensor,selectedTensor_unit]

theorem varyTensor_comp (l : List (Root K P)) (F D : Labels l → Matrices l) :
    varyTensor l F ∘ varyTensor l D =
      varyTensor l (fun x => tensorAfter l (F x) (D x)) := by
  funext v z
  change selectedTensor l (F (coordLabels l z)) (varyTensor l D v) z =
    selectedTensor l (tensorAfter l (F (coordLabels l z)) (D (coordLabels l z))) v z
  rw [← selectedTensor_comp,Function.comp_apply]
  apply fixed_on_fiber
  intro y eq
  rw [varyTensor,eq]

def productChoice (l : List (Root K P)) :
    List (Labels l → Matrices l) → Labels l → Matrices l
  | [], _ => tensorUnit l
  | D::ds, x => tensorAfter l (D x) (productChoice l ds x)

theorem compose_varyTensor (l : List (Root K P)) (ds : List (Labels l → Matrices l)) :
    Window.compose (ds.map (varyTensor l)) = varyTensor l (productChoice l ds) := by
  induction ds with
  | nil => exact (varyTensor_unit _).symm
  | cons D ds ih =>
    rw [List.map_cons,Window.compose,ih,varyTensor_comp]; rfl

theorem factor_actions (roots : List (Root K P)) (l : List (Window.Action K (Coords roots)))
    (each : ∀ a ∈ l, ∃ D : Labels roots → Matrices roots, a.diag = varyTensor roots D) :
    ∃ D, Window.compose (l.map Window.Action.diag) = varyTensor roots D := by
  induction l with
  | nil => exact ⟨_,(varyTensor_unit _).symm⟩
  | cons a l ih =>
    obtain ⟨F,hf⟩ := each a List.mem_cons_self
    obtain ⟨D,hd⟩ := ih (fun b hb => each b (List.mem_cons_of_mem _ hb))
    exact ⟨_,by rw [List.map_cons,Window.compose,hf,hd,varyTensor_comp]⟩

/-- A distinguished occurrence, even if the same root occurs repeatedly. -/
inductive Site (a : Root K P) : List (Root K P) → Type (max 1 u) where
  | here {l} : Site a (a::l)
  | later {l} (b : Root K P) (i : Site a l) : Site a (b::l)

namespace Site
variable {a : Root K P} {l : List (Root K P)}

/-- Insert identities at all other positions. -/
def choice : {l : List (Root K P)} → Site a l → Window.Diagonal K a.I → Matrices l
  | _::l,.here,D => (D,tensorUnit l)
  | _::_,.later b i,D => (Window.unit K b.I,i.choice D)

/-- Apply just the chosen root matrix to the local coordinate, fixing
all other coordinates. Selection may read every label in the tuple. -/
def update : {l : List (Root K P)} → Site a l →
    (Labels l → Window.Diagonal K a.I) → Op K (Coords l)
  | _::l,.here,D,v,z =>
    (D (z.1.1,coordLabels l z.2) z.1.1).f (fun j => v (⟨z.1.1,j⟩,z.2)) z.1.2
  | _::_,.later _ i,D,v,z =>
    i.update (fun y => D (z.1.1,y)) (fun x => v (z.1,x)) z.2

theorem factor (i : Site a l) (D : Labels l → Window.Diagonal K a.I) :
    i.update D = varyTensor l (fun x => i.choice (D x)) := by
  induction i with
  | @here l =>
    funext v z
    let E := D (z.1.1,coordLabels l z.2)
    change _ = kron (Window.onParts E).f (selectedTensor l (tensorUnit l)) v z
    rw [selectedTensor_unit]
    rfl
  | @later l b i ih =>
    funext v z
    exact congrFun (congrFun (ih (fun y => D (z.1.1,y))) (fun x => v (z.1,x))) z.2

end Site

theorem factor_single (roots : List (Root K P)) (l : List (Window.Action K (Coords roots)))
    (each : ∀ a ∈ l, a.diag = id ∨
      ∃ (b : Root K P) (i : Site b roots) (D : Labels roots → Window.Diagonal K b.I),
        a.diag = i.update D) :
    ∃ D, Window.compose (l.map Window.Action.diag) = varyTensor roots D := by
  apply factor_actions
  intro a ha
  rcases each a ha with eq|⟨b,i,D,eq⟩
  · exact ⟨_,eq.trans (varyTensor_unit _).symm⟩
  · exact ⟨_,eq.trans (i.factor D)⟩

end ThinMatmul.WindowShear
