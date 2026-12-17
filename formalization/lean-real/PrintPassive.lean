import SeedModel

/-! Put the passive index into each window's class names. -/
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 800000
namespace ThinMatmul.ChainRows.Prefix.Machine.Indexed
open IntegralAlgebra WindowPower
open ReaderPolicy (WindowData)
open BlockVariance.Reader (Space)
open scoped Classical
section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D C P B Q r h τ : ℕ} {A T L : Type} {g : T → ℚ}
    (c : A) (s : Schedule A) (nd : s.entries.Nodup)

section One
variable (w : A → WindowData (E m) n r g)

def classes : Schedule (Σ i, (w i).X) where
  entries := s.entries.flatMap fun i => (w i).classes.entries.map (Sigma.mk i)
  covers z := List.mem_flatMap.mpr ⟨z.1,s.covers _,List.mem_map.mpr
    ⟨z.2,(w z.1).classes.covers _,rfl⟩⟩

include nd in
theorem distinct : (classes s w).entries.Nodup := by
  refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
  · intro i _
    exact (w i).distinct.map (fun x y e => by cases e; rfl)
  · refine List.Pairwise.imp ?_ nd
    intro i j ne x hx y hy e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Sigma.fst e)

def part : Partition (A × T) (fun x : Σ i, (w i).X => Space ((w x.1).readers x.2)) where
  put x z := (x.1,(w x.1).part.put x.2 z)
  get y := ⟨⟨y.1,((w y.1).part.get y.2).1⟩,((w y.1).part.get y.2).2⟩
  left := by
    rintro ⟨i,x⟩ z
    exact congrArg (fun u : Σ x, Space ((w i).readers x) =>
      (⟨⟨i,u.1⟩,u.2⟩ : Σ y : (Σ j, (w j).X), Space ((w y.1).readers y.2)))
      ((w i).part.left x z)
  right y := Prod.ext rfl ((w y.1).part.right y.2)

def lift (same : ∀ i, (w i).reset.moves = (w c).reset.moves) :
    WindowData (E m) n r (g ∘ Prod.snd : A × T → ℚ) where
  X := Σ i, (w i).X
  ref := ⟨c,(w c).ref⟩
  classes := classes s w
  distinct := distinct s nd w
  readers x := (w x.1).readers x.2
  count x := (w x.1).count x.2
  part := part w
  setup x := (w x.1).setup x.2
  common := by
    rintro ⟨i,x⟩
    exact ((w i).common x).trans
      (((w i).actions.symm.trans (same i)).trans (w c).actions)
  offset x := (w x.1).offset x.2
  fixed x := (w x.1).fixed x.2


end One
end
end ThinMatmul.ChainRows.Prefix.Machine.Indexed
