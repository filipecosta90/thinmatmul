import ThinMatmul.PackedBranchConfig
import ThinMatmul.PackedRestrictionTree

/-!
# Arbitrary held and output legs

A dot is indexed by the leg that does not read it. Reflection
exchanges the two readers before rotating the held leg to its
position in the history. A reflected zero uses the reversed pair
of distinct ranks.
-/
namespace ThinMatmul.PackedBranch
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiState
open ThinMatmul.PackedHistory (Batch Rank)
open ThinMatmul.PackedRestriction (Siblings Node)
universe u
variable {K : Type u} [CommRing K] {w : Batch} {s : Nat} {T : Tensor K}
  {D : Rank w → Tensor K} {G : Config s} {d : Rank w → Config s}

def reflect (f : Siblings T D) : Siblings T.mirror (fun h => (D h).mirror) where
  step h := (f.step h).mirror
  zero i j k ne x hx y hy z hz :=
    (T.mirror_form _ _ _).trans (f.zero i k j (Ne.symm ne) x hx z hz y hy)

noncomputable def swap (f : Siblings (G.tensor K) (fun i => (d i).tensor K)) :
    Siblings (G.reflect.tensor K) (fun i => (d i).reflect.tensor K) :=
  ((reflect f).prepend G.swapIn).post (fun i => (d i).swapOut)

def rotate (held : Fin 3) (G : Config s) : Config s :=
  if held = 0 then G else if held = 1 then G.turn.turn else G.turn

def rotateNode (f : Siblings (G.tensor K) (fun i => (d i).tensor K)) :
    Node ((rotate w.held G).tensor K) (fun i => (rotate w.held (d i)).tensor K) := by
  by_cases h : w.held = 0
  · simp only [rotate,h,ite_true]
    exact f.holdX h
  by_cases j : w.held = 1
  · simp only [rotate,ite_eq_right h,ite_eq_left j,Config.tensor_turn]
    exact f.holdY j
  · simp only [rotate,h,j,ite_false,Config.tensor_turn]
    exact f.holdZ (by omega)

def orient (held : Fin 3) (sw : Bool) (G : Config s) : Config s :=
  rotate held (if sw then G.reflect else G)

noncomputable def orientNode (sw : Bool) (f : Siblings (G.tensor K) (fun i => (d i).tensor K)) :
    Node ((orient w.held sw G).tensor K) (fun i => (orient w.held sw (d i)).tensor K) := by
  cases sw
  · exact rotateNode f
  · exact rotateNode (swap f)

abbrev Dots := Fin 3 → Nat
abbrev Shapes (s : Nat) := Fin s → Shape

def config (I : Nat) (V : Dots) (F : Shapes s) : Config s := ⟨I,V 2,V 0,V 1,F⟩

def place (w : Batch) (V : Dots) (q : Nat) : Dots :=
  fun i => if i = w.held then q else V i

def dotU (w : Batch) (sw : Bool) (V : Dots) := V (if sw then w.left else w.right)
def dotW (w : Batch) (sw : Bool) (V : Dots) := V (if sw then w.right else w.left)

def global (w : Batch) (sw : Bool) (F : Shapes s) : Shapes s :=
  (orient w.held sw ⟨0,0,0,0,F⟩).factors

theorem placed (w : Batch) (sw : Bool) (I : Nat) (V : Dots) (q : Nat) (F : Shapes s) :
    orient w.held sw ⟨I,dotU w sw V,q,dotW w sw V,F⟩ =
      config I (place w V q) (global w sw F) := by
  obtain ⟨s,k,h,held⟩ := w
  have : held = 0 ∨ held = 1 ∨ held = 2 := by omega
  rcases this with rfl|rfl|rfl <;> cases sw <;> rfl

end ThinMatmul.PackedBranch
