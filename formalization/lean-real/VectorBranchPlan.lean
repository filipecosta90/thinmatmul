import VectorBranchTree

/-!
# The direct group reader

The depth is at most the total number of active roots over all
batches, counted with multiplicity. This bound does not involve
the number of admissible histories or the number of pooled dots.
-/
namespace ThinMatmul.IntegralAlgebra.VectorBranch
open MultiTensor (Tensor Restriction)
open PackedHistory (Batch Rank History)
open PackedRestriction (Node Tree)
open PackedBranch
open Oriented (FitsJob)
noncomputable section
open Classical
variable {m P B s I H : ℕ} {hm : 0 < m} {w : Batch} {l r : List Batch}
    {T U C : Tensor (K hm)} {D : Rank w → Tensor (K hm)}

def Compiled (P B : ℕ) (f : Tree l T C) :=
  Reading P B 0 T.xs C.xs (fun i => (f.run i).maps.left) ∧
  Reading P B 1 T.ys C.ys (fun i => (f.run i).maps.right) ∧
  Reading P B 2 T.zs C.zs (fun i => (f.run i).maps.out)

namespace Compiled

theorem transport {T' C' : Tensor (K hm)} {f : Tree l T C} {g : Tree l T' C'}
    (c : Compiled P B f) (x : T = T') (y : C = C') (e : HEq g f) : Compiled P B g := by
  subst T' C'
  exact (eq_of_heq e).symm ▸ c

theorem leaf {f : Restriction T C} (c : Routing f) : Compiled P B (Tree.leaf f) :=
  ⟨Reading.leaf c.1,Reading.leaf c.2.1,Reading.leaf c.2.2⟩

theorem prepend {f : Tree l T C} {g : Restriction U T}
    (c : Compiled P B f) (r : Routing g) (nd : T.Distinct) :
    Compiled P B (f.prepend g) :=
  ⟨c.1.prepend r.1 nd.1,c.2.1.prepend r.2.1 nd.2.1,c.2.2.prepend r.2.2 nd.2.2⟩

theorem post {f : Tree l T C} {g : History l → Restriction C U}
    (c : Compiled P B f) (r : ∀ i, Routing (g i)) (nd : C.Distinct) :
    Compiled P B (f.post g) :=
  ⟨c.1.post (fun i => (r i).1) nd.1,c.2.1.post (fun i => (r i).2.1) nd.2.1,
    c.2.2.post (fun i => (r i).2.2) nd.2.2⟩

theorem branch {f : Node T D} {g : ∀ i, Tree l (D i) C}
    (c : Oriented P B f) (q : ∀ i, Compiled P B (g i)) (nd : ∀ i, (D i).Distinct) :
    Compiled P B (Tree.branch f g) :=
  ⟨Reading.branch c.1 (fun i => (q i).1) (fun i => (nd i).1),
    Reading.branch c.2.1 (fun i => (q i).2.1) (fun i => (nd i).2.1),
    Reading.branch c.2.2 (fun i => (q i).2.2) (fun i => (nd i).2.2)⟩

theorem append {f : Tree l T U} {g : History l → Tree r U C}
    (c : Compiled P B f) (q : ∀ i, Compiled P B (g i)) (nd : U.Distinct) :
    Compiled P B (PackedBranch.append f g) :=
  ⟨c.1.append (fun i => (q i).1) nd.1,c.2.1.append (fun i => (q i).2.1) nd.2.1,
    c.2.2.append (fun i => (q i).2.2) nd.2.2⟩

variable {F G : Shapes s} {V : Dots} {jobs : List Job} {bs : List (List Job)}

theorem plan (Q : Plan s jobs F G) (small : ∀ j ∈ jobs, Oriented.Acceptable P B j) (I : ℕ) (V : Dots) :
    Compiled P B (Q.tree (K hm) I V) := by
  induction Q generalizing V with
  | done π perm eq =>
    rw [Plan.tree]
    exact leaf (Routing.roots I _ perm eq)
  | @fork j l G a tail ih =>
    rw [Plan.tree]
    refine transport ?_ ?_ ?_ ((mpr_h ..).trans (mpr_h ..))
    · apply branch
      · exact Oriented.acceptedNode a I _ (small j List.mem_cons_self)
      · intro h
        refine transport (ih h (fun k h => small k (List.mem_cons_of_mem _ h)) (times V j.after))
          ?_ rfl (mp_h ..)
        rw [shift_step]
      · exact fun _ => MultiState.Config.distinct _
    · rw [input_step]
    · rw [output_step]
  | @sort j l G a tail ih =>
    rw [Plan.tree]
    refine transport ?_ ?_ ?_ ((mpr_h ..).trans (mpr_h ..))
    · apply branch
      · exact Oriented.acceptedSorted a I _ (small j List.mem_cons_self)
      · intro h
        refine transport (ih (fun k h => small k (List.mem_cons_of_mem _ h)) (times V j.after))
          ?_ rfl (mp_h ..)
        rw [shift_step]
      · exact fun _ => MultiState.Config.distinct _
    · rw [input_step]
    · rw [output_step]

theorem pool (Q : Plan s jobs F G) (small : ∀ j ∈ jobs, Oriented.Acceptable P B j) (I : ℕ)
    {x : Pools} (pos : 0 < H) (ok : Pooled jobs H V x) :
    Compiled P B (Q.pool (K hm) I pos ok) := by
  unfold Plan.pool Plan.crop trim
  apply post
  · apply prepend
    · exact plan Q small I _
    · exact Routing.roots ..
    · exact MultiState.Config.distinct _
  · exact fun _ => Routing.roots ..
  · exact MultiState.Config.distinct _

theorem accepted (g : Group s H bs V F G) (small : ∀ l ∈ bs, ∀ j ∈ l, Oriented.Acceptable P B j)
    (I : ℕ) (pos : 0 < H) : Compiled P B (g.read (K hm) (Group.direct (K hm)) I pos) := by
  induction g with
  | done =>
    rw [Group.read]
    apply leaf
    simp only [Routing,Restriction.pass,MultiTensor.route]
    exact ⟨Route.of_inj id (fun _ h => h) Function.injective_id,
      Route.of_inj id (fun _ h => h) Function.injective_id,
      Route.of_inj id (fun _ h => h) Function.injective_id⟩
  | step Q x ok tail ih =>
    rw [Group.read]
    apply append
    · exact pool Q (small _ List.mem_cons_self) I pos ok
    · exact fun _ => ih (fun l h => small l (List.mem_cons_of_mem _ h))
    · exact MultiState.Config.distinct _

theorem group (g : Group s H bs V F G) (small : ∀ l ∈ bs, ∀ j ∈ l, FitsJob P B j)
    (I : ℕ) (pos : 0 < H) : Compiled P B (g.read (K hm) (Group.direct (K hm)) I pos) :=
  accepted g (fun l hl j hj => ⟨.inl (small l hl j hj).1,(small l hl j hj).2⟩) I pos

theorem byResidue (g : Group s H bs V F G)
    (small : ∀ l ∈ bs, ∀ j ∈ l, (j.p+3)*(j.p+1) ≤ P ∧ 2*(j.p+1) ≤ 2^B)
    (I : ℕ) (pos : 0 < H) : Compiled P B (g.read (K hm) (Group.direct (K hm)) I pos) :=
  accepted g (fun l hl j hj => ⟨.inr (small l hl j hj).1,(small l hl j hj).2⟩) I pos

end Compiled
end
end ThinMatmul.IntegralAlgebra.VectorBranch
