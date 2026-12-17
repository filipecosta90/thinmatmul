import ThinMatmul.PackedBranchJob

/-!
# Cropping the three dots and sorting arbitrary roots

Each pair of legs uses the same prefix injection for its shared
index. A permutation of the surviving factors can depend on the
entire history, including all earlier active root choices.
-/
namespace ThinMatmul.PackedBranch
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiState
open ThinMatmul.Interpolate (Reorders)
universe u
variable {s I : Nat} {A B : Dots} {F G : Shapes s} {π : Fin s → Fin s}

def Fits (A B : Dots) := ∀ i, A i ≤ B i

theorem Fits.refl (A : Dots) : Fits A A := fun _ => Nat.le_refl _

theorem onto (perm : Reorders π) (i : Fin s) : ∃ j, π j = i := by
  obtain ⟨j,_,e⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_finRange i))
  exact ⟨j,e⟩

def wire {a b c d : Nat} (ac : a ≤ c) (bd : b ≤ d)
    (π : Fin s → Fin s) (x : Coord I a b s) : Coord I c d s :=
  (x.1,Fin.castLE ac x.2.1,Fin.castLE bd x.2.2.1,x.2.2.2 ∘ π)

theorem wire_mem {a b c d : Nat} (ac : a ≤ c) (bd : b ≤ d) {x : Coord I a b s}
    (eq : F = G ∘ π) (f : Shape → Nat) (mem : x ∈ schedule I a b (f ∘ G)) :
    wire ac bd π x ∈ schedule I c d (f ∘ F) := by
  subst F
  exact scheduled.mpr (fun i => scheduled.mp mem (π i))

theorem cast_eq {m n : Nat} (h : m ≤ n) (x y : Fin m) :
    Fin.castLE h x = Fin.castLE h y ↔ x = y := by
  simp only [Fin.ext_iff,Fin.val_castLE]

theorem wire_good (fit : Fits B A) (perm : Reorders π) (eq : F = G ∘ π)
    (x : (config I B G).X) (y : (config I B G).Y) (z : (config I B G).Z) :
    (config I A F).good (wire (fit 2) (fit 1) π x)
      (wire (fit 0) (fit 2) π y) (wire (fit 1) (fit 0) π z) ↔
    (config I B G).good x y z := by
  subst F
  simp only [Config.good,config,wire,cast_eq,Function.comp_apply]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ⟨?_,fun h i => h (π i)⟩))
  intro h i
  obtain ⟨j,rfl⟩ := onto perm i
  exact h j

noncomputable section
open scoped Classical

def routeRoots (K : Type u) [CommRing K] (I : Nat) (fit : Fits B A)
    (perm : Reorders π) (eq : F = G ∘ π) :
    Restriction ((config I A F).tensor K) ((config I B G).tensor K) := by
  refine ⟨_,route_valid (B:=(config I B G).tensor K) (Config.distinct (config I A F))
    (wire (fit 2) (fit 1) π) (wire (fit 0) (fit 2) π) (wire (fit 1) (fit 0) π)
    (fun _ => wire_mem _ _ eq Shape.x) (fun _ => wire_mem _ _ eq Shape.y)
    (fun _ => wire_mem _ _ eq Shape.z) ?_⟩
  intro x _ y _ z _
  have h := wire_good (I:=I) fit perm eq x y z
  refine @ite_cond_congr K _ _ ?_ ?_ 1 0 (propext h)

def trim (K : Type u) [CommRing K] (I : Nat) (F : Shapes s) (fit : Fits B A) :
    Restriction ((config I A F).tensor K) ((config I B F).tensor K) :=
  routeRoots K I fit (π:=id) (by simp [Reorders]) rfl

end
end ThinMatmul.PackedBranch
