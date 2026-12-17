import RouteSheet
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiState
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings Node)
open ScanCircuit (sumOn)
universe u
variable {K : Type u} [CommRing K] {X Y Z R : Type} {s t l I Q U V W v a b c r n : Nat}
  {T D A B : Tensor K} {w : Batch} {e : Bool}
noncomputable section
open scoped Classical

namespace Test

abbrev Tables (T : Tensor K) (L : Rank w → Tensor K) := ∀ i, Maps T (L i)

abbrev View (K : Type u) [CommRing K] (G : Config s) (d : Rank w → Config s) :=
  Tables (G.tensor K) (fun i => (d i).tensor K)

def Correct {L : Rank w → Tensor K} (f : Node T L) (g : Tables T L) :=
  ∀ i, (f.step i).maps = g i

theorem transport {L L' : Rank w → Tensor K}
    {f : Node T L} {g : Tables T L} {f' : Node D L'} {g' : Tables D L'}
    (p : Correct f g) (a : T = D) (b : L = L') (hf : HEq f' f) (hg : HEq g' g) :
    Correct f' g' := by
  subst D L'
  rw [eq_of_heq hf,eq_of_heq hg]
  exact p

theorem mpr {α β : Type u} (e : α = β) (x : β) : HEq (e.mpr x) x := by cases e; rfl
theorem mp {α β : Type u} (e : α = β) (x : α) : HEq (e.mp x) x := by cases e; rfl

variable {G : Config s} {d : Rank w → Config s}
    (f : Siblings (G.tensor K) (fun i => (d i).tensor K))
    (g : View K G d)

def reflect (g : View K G d) : View K G.reflect (fun i => (d i).reflect) :=
  fun i => (mirror G).repack (mirror (d i)) (g i).mirror

theorem reflect_eq (p : ∀ i, (f.step i).maps = g i) :
    ∀ i, ((swap f).step i).maps = reflect g i := by
  intro i
  have x : ((G.tensor K).mirror).Distinct := ⟨(G.distinct (K:=K)).1,(G.distinct (K:=K)).2.2,(G.distinct (K:=K)).2.1⟩
  have y : (((d i).tensor K).mirror).Distinct :=
    ⟨((d i).distinct (K:=K)).1,((d i).distinct (K:=K)).2.2,((d i).distinct (K:=K)).2.1⟩
  refine Eq.trans (Rails.repack_eq _ _ x y (swapIn G) (swapOut (d i))
    (f.step i).maps.mirror) ?_
  rw [p]
  rfl

def face (g : View K G d) :
    View K (rotate w.held G) (fun i => rotate w.held (d i)) := by
  unfold View
  by_cases h : w.held = 0
  · simp only [rotate,h,ite_true]
    exact g
  by_cases j : w.held = 1
  · simp only [rotate,ite_eq_right h,ite_eq_left j,Config.tensor_turn]
    exact fun i => (g i).cycle.cycle
  · simp only [rotate,h,j,ite_false,Config.tensor_turn]
    exact fun i => (g i).cycle

theorem face_eq (p : ∀ i, (f.step i).maps = g i) : Correct (rotateNode f) (face g) := by
  by_cases h : w.held = 0
  · have b : Correct (f.holdX h) g := p
    apply transport b
    · simp only [rotate,h,ite_true]
    · simp only [rotate,h,ite_true]
    · unfold rotateNode
      rw [dite_eq_left h]
      exact mpr ..
    · unfold face
      rw [dite_eq_left h]
      exact mpr ..
  by_cases j : w.held = 1
  · have b : Correct (f.holdY j) (fun i => (g i).cycle.cycle) := by
      intro i
      exact congrArg (fun t => t.cycle.cycle) (p i)
    apply transport b
    · simp only [rotate,ite_eq_right h,ite_eq_left j,Config.tensor_turn]
    · simp only [rotate,ite_eq_right h,ite_eq_left j,Config.tensor_turn]
    · unfold rotateNode
      rw [dite_eq_right h,dite_eq_left j]
      exact mpr ..
    · unfold face
      rw [dite_eq_right h,dite_eq_left j]
      exact mpr ..
  · have b : Correct (f.holdZ (by omega)) (fun i => (g i).cycle) := by
      intro i
      exact congrArg Maps.cycle (p i)
    apply transport b
    · simp only [rotate,h,j,ite_false,Config.tensor_turn]
    · simp only [rotate,h,j,ite_false,Config.tensor_turn]
    · unfold rotateNode
      rw [dite_eq_right h,dite_eq_right j]
      exact mpr ..
    · unfold face
      rw [dite_eq_right h,dite_eq_right j]
      exact mpr ..

def turn (sw : Bool) (g : View K G d) :
    View K (orient w.held sw G) (fun i => orient w.held sw (d i)) := by
  cases sw
  · exact face g
  · exact face (reflect g)

theorem turn_eq (sw : Bool) (p : ∀ i, (f.step i).maps = g i) :
    Correct (orientNode sw f) (turn sw g) := by
  cases sw
  · exact face_eq f g p
  · exact face_eq (swap f) (reflect g) (reflect_eq f g p)

end Test
end
end ThinMatmul.PackedBranch.Parallel
