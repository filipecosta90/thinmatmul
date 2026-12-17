import ThinMatmul.PackedBranchStack

/-!
# Entry and exit maps for the flattened batch

The common reserve carries the independent copy number and the part
of the dot not used by this batch. Crop once on entry or exit. A zero
length is harmless since off-schedule target columns are set to zero.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.BatchCanonical
open ThinMatmul.MultiState (Shape Block held_mem reader_mem)
open ThinMatmul.Copies (combine)
universe u
variable {K : Type u} [CommRing K] {s v I Q D V : Nat}
noncomputable section
open scoped Classical
namespace Stack
variable {T : Tensor K} {a : MultiState.Block s} (g : Stack T v a.active)

abbrev base (K : Type u) [CommRing K] (I V : Nat) (a : MultiState.Block s) :=
  state K I V s a.x a.y a.z a.flip

def sendX (x : T.X × Fin I) : Held I s := (x.2,g.x.degree x.1)

def sendY (y : T.Y × Fin I × Fin Q) : BatchCanonical.Reader I (Q*v) s :=
  (y.2.1,combine y.2.2 (g.y.tag y.1),g.y.degree y.1)

def sendZ (z : T.Z × Fin I × Fin Q) : BatchCanonical.Reader I (Q*v) s :=
  (z.2.1,combine z.2.2 (g.z.tag z.1),g.z.degree z.1)

def castDot (h : D ≤ V) (y : BatchCanonical.Reader I D s) : BatchCanonical.Reader I V s :=
  (y.1,Fin.castLE h y.2.1,y.2.2)

theorem same (h : Q*v ≤ V) (x : T.X × Fin I)
    (y : T.Y × Fin I × Fin Q) (z : T.Z × Fin I × Fin Q) :
    (base K I V a).coeff (g.sendX x) (castDot h (g.sendY y)) (castDot h (g.sendZ z)) =
    (T.prod (PackedBranch.reserve K I Q)).coeff x y z := by
  have cast (i j : Fin (Q*v)) : Fin.castLE h i = Fin.castLE h j ↔ i = j := by
    simp [Fin.ext_iff]
  simp only [base,state,sendX,castDot,sendY,sendZ,cast,combine_same,MultiState.Block.matching,
    Tensor.prod,PackedBranch.reserve,g.correct]
  grind

def take (I : Nat) (h : Q*v ≤ V) :
    Restriction (base K I V a) (T.prod (PackedBranch.reserve K I Q)) :=
  ⟨_,route_valid (A:=base K I V a) (B:=T.prod (PackedBranch.reserve K I Q))
    (state_distinct ..) g.sendX (castDot h ∘ g.sendY) (castDot h ∘ g.sendZ)
    (fun x _ => held_mem.mpr (g.x.bound x.1))
    (fun y _ => reader_mem.mpr (g.y.bound y.1))
    (fun z _ => reader_mem.mpr (g.z.bound z.1))
    (fun x _ y _ z _ => g.same h x y z)⟩

def flatten (I Q : Nat) :
    Restriction (T.prod (PackedBranch.reserve K I Q)) (base K I (Q*v) a) := by
  let U := T.prod (PackedBranch.reserve K I Q)
  let B := base K I (Q*v) a
  have cx (x : B.X) (hx : x ∈ B.xs) : ∃ i : U.X, g.sendX i = x := by
    obtain ⟨i,_,hi⟩ := g.x.onto 0 x.2 (held_mem.mp hx)
    exact ⟨(i,x.1),Prod.ext rfl hi⟩
  have cy (x : B.Y) (hx : x ∈ B.ys) : ∃ i : U.Y, g.sendY i = x := by
    obtain ⟨j,k,e⟩ := factor_index x.2.1
    obtain ⟨i,h,hi⟩ := g.y.onto k x.2.2 (reader_mem.mp hx)
    exact ⟨(i,x.1,j),Prod.ext rfl (Prod.ext ((congrArg (combine j) h).trans e) hi)⟩
  have cz (x : B.Z) (hx : x ∈ B.zs) : ∃ i : U.Z, g.sendZ i = x := by
    obtain ⟨j,k,e⟩ := factor_index x.2.1
    obtain ⟨i,h,hi⟩ := g.z.onto k x.2.2 (reader_mem.mp hx)
    exact ⟨(i,x.1,j),Prod.ext rfl (Prod.ext ((congrArg (combine j) h).trans e) hi)⟩
  let f : Maps U B :=
    ⟨fun x => if h : x ∈ B.xs then delta (cx x h).choose else fun _ => 0,
     fun y => if h : y ∈ B.ys then delta (cy y h).choose else fun _ => 0,
     fun z => if h : z ∈ B.zs then delta (cz z h).choose else fun _ => 0⟩
  refine ⟨f,?_⟩
  intro x hx y hy z hz
  change U.form (f.left x) (f.right y) (f.out z) = B.coeff x y z
  dsimp only [f]
  rw (config := {transparency := .default}) [dite_eq_left hx,dite_eq_left hy,dite_eq_left hz]
  have all (j : Fin I × Fin Q) : j ∈ (PackedBranch.reserve K I Q).ys :=
    mem_pair (List.mem_finRange _) (List.mem_finRange _)
  refine (Tensor.one_entry (A:=U) (g.distinct.prod (PackedBranch.reserve_nd I Q))
    (cx x hx).choose (mem_pair (g.x.cover _) (List.mem_finRange _))
    (cy y hy).choose (mem_pair (g.y.cover _) (all _)) (cz z hz).choose (mem_pair (g.z.cover _) (all _))).trans ?_
  refine (g.same (Nat.le_refl (Q*v)) (cx x hx).choose (cy y hy).choose (cz z hz).choose).symm.trans ?_
  rw [(cx x hx).choose_spec,(cy y hy).choose_spec,(cz z hz).choose_spec]
  rfl

end Stack
end
end ThinMatmul.PackedBranch.Parallel
