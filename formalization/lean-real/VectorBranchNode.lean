import VectorBranchRouting
import VectorBranchSparse

/-!
# The six orientations of a physical split

Neither a change of orientation nor the final sort adds any layers.
All bounds use either the full alphabet or the residue support.
-/
namespace ThinMatmul.IntegralAlgebra.VectorBranch
open MultiTensor (Tensor)
open PackedBranch
open PackedHistory (Batch Active Rank)
open PackedRestriction (Siblings Node)
open MultiState (Config)
noncomputable section
open Classical
variable {m P B I Q V D s t d a b c r p : ℕ} {hm : 0 < m}
    {w : Batch} {R : Type} [DecidableEq R]

theorem mpr_h {α β : Type} (e : α = β) (x : β) : HEq (e.mpr x) x := by cases e; rfl
theorem mp_h {α β : Type} (e : α = β) (x : α) : HEq (e.mp x) x := by cases e; rfl

namespace Family

theorem canonical (A : Active R w) (size : (p+1)*r = b+c+a)
    (v : Rank w → Interpolate.Labels w.s) (room : Q*(p+1)^w.s ≤ V)
    (fit : D ≤ Q*(p+2)^(w.s-w.k)) (I : ℕ) (π : Rank w → Fin w.s → Fin w.s)
    (ok : ∀ h, Interpolate.Reorders (π h) ∧ A.labels h = v h ∘ π h)
    (small : (p+1)*(b+r+a) ≤ P ∨ (p+3)*(p+1) ≤ P) (height : 2*(p+1) ≤ 2^B) :
    Family P B w.s (canonicalAt (BinarySplit.laws (K hm) size) A v room fit I π ok) := by
  apply Family.post
  · apply Family.prepend
    · rcases small with h|h
      · exact (fork A size h height).keep _
      · exact (Fork.sparse A size h height).keep _
    · exact Routing.take _ _ _ _ _
    · exact MultiTensor.Tensor.Distinct.prod (A:=PackedBranch.source _ _ _ _ _ _) ⟨Panel.indices_nodup _ (List.nodup_finRange _) _, Panel.indices_nodup _ (BatchRestriction.cells_nd ..) _, Panel.indices_nodup _ (BatchRestriction.cells_nd ..) _⟩ (reserve_nd _ _)
  · exact fun h => Routing.give I a b c (ok h).1 (ok h).2 _
  · exact fun _ => (branch_distinct ..).prod (reserve_nd I Q)

theorem configurations (A : Active R w) (size : (p+1)*r = b+c+a)
    (v : Rank w → Interpolate.Labels w.s) (room : Q*(p+1)^w.s ≤ V)
    (fit : D ≤ Q*(p+2)^(w.s-w.k)) (I U W : ℕ) (δ : MultiState.Split s w.s t)
    (rest : Shapes t) (π : Rank w → Fin w.s → Fin w.s)
    (ok : ∀ h, Interpolate.Reorders (π h) ∧ A.labels h = v h ∘ π h)
    (small : (p+1)*(b+r+a) ≤ P ∨ (p+3)*(p+1) ≤ P) (height : 2*(p+1) ≤ 2^B) :
    Family P B w.s
      (configurationsAt (BinarySplit.laws (K hm) size) A v room fit I U W δ rest π ok) := by
  apply Family.post
  · apply Family.prepend
    · exact (canonical A size v room fit I π ok small height).keep _
    · exact Routing.isolate .. 
    · exact MultiState.separated_nd (K:=K hm) I U V W (MultiState.parent w.s a b r) rest
  · exact fun h => Routing.restore ..
  · exact fun h => MultiState.separated_nd (K:=K hm) I U D W (MultiState.child a b c (v h)) rest

theorem swapped {G : Config s} {L : Rank w → Config s}
    {f : Siblings (G.tensor (K hm)) (fun h => (L h).tensor (K hm))}
    (c : Family P B d f) : Family P B d (swap f) := by
  have a : Family P B d (PackedBranch.reflect f) := ⟨c.1,c.2.2,c.2.1⟩
  apply Family.post
  · exact a.prepend (Routing.swapIn G) ⟨(G.distinct (K:=K hm)).1,(G.distinct (K:=K hm)).2.2,(G.distinct (K:=K hm)).2.1⟩
  · exact fun i => Routing.swapOut (L i)
  · exact fun i => ⟨((L i).distinct (K:=K hm)).1,((L i).distinct (K:=K hm)).2.2,((L i).distinct (K:=K hm)).2.1⟩
end Family

def Oriented {T : Tensor (K hm)} {L : Rank w → Tensor (K hm)} (P B : ℕ) (f : Node T L) :=
  Fan P B w.s (w.held = 0) T.xs (fun i => (L i).xs) (fun i => (f.step i).maps.left) ∧
  Fan P B w.s (w.held = 1) T.ys (fun i => (L i).ys) (fun i => (f.step i).maps.right) ∧
  Fan P B w.s (w.held = 2) T.zs (fun i => (L i).zs) (fun i => (f.step i).maps.out)

namespace Oriented
theorem transport {T T' : Tensor (K hm)} {L L' : Rank w → Tensor (K hm)}
    {f : Node T L} {g : Node T' L'} (c : Oriented P B f) (x : T = T') (y : L = L')
    (e : HEq g f) : Oriented P B g := by
  subst T' L'
  exact (eq_of_heq e).symm ▸ c

variable {G : Config s} {L : Rank w → Config s}
    {f : Siblings (G.tensor (K hm)) (fun h => (L h).tensor (K hm))}

theorem rotate (c : Family P B w.s f) : Oriented P B (rotateNode f) := by
  unfold rotateNode
  split
  · rename_i h
    have q : Oriented P B (f.holdX h) := by simp [Oriented,h]; exact c
    exact transport q (by simp [PackedBranch.rotate,h])
      (by simp [PackedBranch.rotate,h]) (mpr_h ..)
  split
  · rename_i ne h
    have q : Oriented P B (f.holdY h) := by
      simp only [Oriented,h,show ((1 : Fin 3) = 0) = False by decide,
        show ((1 : Fin 3) = 2) = False by decide,eq_self]
      exact ⟨c.2.2,c.1,c.2.1⟩
    exact transport q (by simp [PackedBranch.rotate,h,Config.tensor_turn])
      (by simp [PackedBranch.rotate,h,Config.tensor_turn]) (mpr_h ..)
  · have h : w.held = 2 := by omega
    have q : Oriented P B (f.holdZ h) := by
      simp only [Oriented,h,show ((2 : Fin 3) = 0) = False by decide,
        show ((2 : Fin 3) = 1) = False by decide,eq_self]
      exact ⟨c.2.1,c.2.2,c.1⟩
    exact transport q (by simp [PackedBranch.rotate,h,Config.tensor_turn])
      (by simp [PackedBranch.rotate,h,Config.tensor_turn]) (mpr_h ..)

theorem orient (sw : Bool) (c : Family P B w.s f) : Oriented P B (orientNode sw f) := by
  cases sw
  · exact rotate c
  · exact rotate c.swapped


variable {j : Job}

def FitsJob (P B : ℕ) (j : Job) := (j.p+1)*(j.b+j.r+j.a) ≤ P ∧ 2*(j.p+1) ≤ 2^B

def Acceptable (P B : ℕ) (j : Job) :=
  ((j.p+1)*(j.b+j.r+j.a) ≤ P ∨ (j.p+3)*(j.p+1) ≤ P) ∧ 2*(j.p+1) ≤ 2^B

theorem acceptedNode (a : Layout s j) (I : ℕ) (V : Dots) (small : Acceptable P B j) :
    Oriented P B (a.node (K hm) I V) := by
  let Q := V j.batch.held
  let g := unsorted (BinarySplit.laws (K hm) j.size) a.active
    (Nat.le_refl (Q*j.entry)) (Nat.le_refl (Q*j.exit)) I
    (dotU j.batch j.sw V) (dotW j.batch j.sw V) a.split a.rest
  have c : Family P B j.batch.s g := by
    unfold g unsorted
    exact Family.configurations _ _ _ _ _ _ _ _ _ _ _ _ small.1 small.2
  apply transport (orient j.sw c)
  · rw [j.times_before]
    exact congrArg (fun z => Config.tensor z (K hm)) (placed ..)
  · funext i
    rw [j.times_after]
    exact congrArg (fun z => Config.tensor z (K hm)) (placed ..)
  · unfold Layout.node
    refine HEq.trans (mpr_h ..) ?_
    refine HEq.trans (mpr_h ..) ?_
    exact mp_h ..

theorem acceptedSorted (a : Layout s j) (I : ℕ) (V : Dots) (small : Acceptable P B j) :
    Oriented P B (a.sortedNode (K hm) I V) := by
  let Q := V j.batch.held
  let g := sortedStep (BinarySplit.laws (K hm) j.size) a.active
    (Nat.le_refl (Q*j.entry)) (Nat.le_refl (Q*j.exit)) I
    (dotU j.batch j.sw V) (dotW j.batch j.sw V) a.split a.rest
  have c : Family P B j.batch.s g := by
    unfold g sortedStep PackedBranch.configurations
    exact Family.configurations _ _ _ _ _ _ _ _ _ _ _ _ small.1 small.2
  apply transport (orient j.sw c)
  · rw [j.times_before]
    exact congrArg (fun z => Config.tensor z (K hm)) (placed ..)
  · funext i
    rw [j.times_after]
    exact congrArg (fun z => Config.tensor z (K hm)) (placed ..)
  · unfold Layout.sortedNode
    refine HEq.trans (mpr_h ..) ?_
    refine HEq.trans (mpr_h ..) ?_
    exact mp_h ..

theorem node (a : Layout s j) (I : ℕ) (V : Dots) (small : FitsJob P B j) :
    Oriented P B (a.node (K hm) I V) :=
  acceptedNode a I V ⟨.inl small.1,small.2⟩

theorem sortedNode (a : Layout s j) (I : ℕ) (V : Dots) (small : FitsJob P B j) :
    Oriented P B (a.sortedNode (K hm) I V) :=
  acceptedSorted a I V ⟨.inl small.1,small.2⟩

end Oriented

end
end ThinMatmul.IntegralAlgebra.VectorBranch
