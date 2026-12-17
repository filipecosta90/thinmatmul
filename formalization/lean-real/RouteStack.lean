import RouteRails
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

namespace Stack
open Test
variable {a : MultiState.Block s} (g : Stack T v a.active)

def accept (hg : g.closed) (I : Nat) (room : Q*v ≤ V) :
    Rails (T.prod (PackedBranch.reserve K I Q)) (base K I V a) := by
  have cast : Function.Injective (castDot (s:=s) (I:=I) room) := by
    intro x y hxy
    simp only [castDot,Prod.mk.injEq,PackedBranch.cast_eq] at hxy
    exact Prod.ext hxy.1 (Prod.ext hxy.2.1 hxy.2.2)
  exact ⟨⟨g.sendX,injX hg,fun x _ => held_mem.mpr (g.x.bound x.1)⟩,
    ⟨castDot room ∘ g.sendY,fun _ _ e => injY hg (cast e),fun x _ => reader_mem.mpr (g.y.bound x.1)⟩,
    ⟨castDot room ∘ g.sendZ,fun _ _ e => injZ hg (cast e),fun x _ => reader_mem.mpr (g.z.bound x.1)⟩⟩

def release (hg : g.closed) (I Q : Nat) :
    Rails (T.prod (PackedBranch.reserve K I Q)) (base K I (Q*v) a) :=
  ⟨⟨g.sendX,injX hg,fun x _ => held_mem.mpr (g.x.bound x.1)⟩,
    ⟨g.sendY,injY hg,fun x _ => reader_mem.mpr (g.y.bound x.1)⟩,
    ⟨g.sendZ,injZ hg,fun x _ => reader_mem.mpr (g.z.bound x.1)⟩⟩

theorem accept_ok (hg : g.closed) (I : Nat) (room : Q*v ≤ V) :
    (g.accept hg I room).inward (g.take I room).maps :=
  ⟨fun _ _ => same_delta _ _,fun _ _ => same_delta _ _,fun _ _ => same_delta _ _⟩


theorem off_left (y : (base K I (Q*v) a).X) (bad : y ∉ (base K I (Q*v) a).xs) :
    (g.flatten I Q).maps.left y = fun _ => 0 := by
  simp only [flatten]
  rw (config := {transparency := .default}) [dite_eq_right bad]

theorem missing_left (hg : g.closed) (y : (base K I (Q*v) a).X)
    (missing : ¬ ∃ t ∈ (T.prod (PackedBranch.reserve K I Q)).xs,
      (g.release hg I Q).x.move t = y) : y ∉ (base K I (Q*v) a).xs := by
  intro hy
  apply missing
  obtain ⟨i,_,hi⟩ := g.x.onto 0 y.2 (held_mem.mp hy)
  exact ⟨(i,y.1),mem_pair (g.x.cover _) (List.mem_finRange _),Prod.ext rfl hi⟩


theorem off_right (y : (base K I (Q*v) a).Y) (bad : y ∉ (base K I (Q*v) a).ys) :
    (g.flatten I Q).maps.right y = fun _ => 0 := by
  simp only [flatten]
  rw (config := {transparency := .default}) [dite_eq_right bad]

theorem missing_right (hg : g.closed) (y : (base K I (Q*v) a).Y)
    (missing : ¬ ∃ t ∈ (T.prod (PackedBranch.reserve K I Q)).ys,
      (g.release hg I Q).y.move t = y) : y ∉ (base K I (Q*v) a).ys := by
  intro hy
  apply missing
  obtain ⟨j,k,e⟩ := factor_index y.2.1
  obtain ⟨i,h,hi⟩ := g.y.onto k y.2.2 (reader_mem.mp hy)
  exact ⟨(i,y.1,j),mem_pair (g.y.cover _) (mem_pair (List.mem_finRange _) (List.mem_finRange _)),
    Prod.ext rfl (Prod.ext ((congrArg (Copies.combine j) h).trans e) hi)⟩


theorem off_out (y : (base K I (Q*v) a).Z) (bad : y ∉ (base K I (Q*v) a).zs) :
    (g.flatten I Q).maps.out y = fun _ => 0 := by
  simp only [flatten]
  rw (config := {transparency := .default}) [dite_eq_right bad]

theorem missing_out (hg : g.closed) (y : (base K I (Q*v) a).Z)
    (missing : ¬ ∃ t ∈ (T.prod (PackedBranch.reserve K I Q)).zs,
      (g.release hg I Q).z.move t = y) : y ∉ (base K I (Q*v) a).zs := by
  intro hy
  apply missing
  obtain ⟨j,k,e⟩ := factor_index y.2.1
  obtain ⟨i,h,hi⟩ := g.z.onto k y.2.2 (reader_mem.mp hy)
  exact ⟨(i,y.1,j),mem_pair (g.z.cover _) (mem_pair (List.mem_finRange _) (List.mem_finRange _)),
    Prod.ext rfl (Prod.ext ((congrArg (Copies.combine j) h).trans e) hi)⟩


theorem release_ok (hg : g.closed) (I Q : Nat) :
    (g.release hg I Q).outward (g.flatten I Q).maps := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i _ x _
    exact (congrFun (flatten_left (I:=I) (Q:=Q) hg i) x).trans (same_delta _ _)
  · intro y h t _
    exact congrFun (g.off_left y (g.missing_left hg y h)) t
  · intro i _ x _
    exact (congrFun (flatten_right (I:=I) (Q:=Q) hg i) x).trans (same_delta _ _)
  · intro y h t _
    exact congrFun (g.off_right y (g.missing_right hg y h)) t
  · intro i _ x _
    exact (congrFun (flatten_out (I:=I) (Q:=Q) hg i) x).trans (same_delta _ _)
  · intro y h t _
    exact congrFun (g.off_out y (g.missing_out hg y h)) t

end Stack
end
end ThinMatmul.PackedBranch.Parallel
