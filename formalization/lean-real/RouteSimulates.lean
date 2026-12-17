import RoutePhysical

/-! Compare a routed plan to operators on a common space. At each step,
missing addresses carry zero vectors. The inductive comparison is a
linear identity, so only the particular row read out at the end needs
to be separated from other live positions. -/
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
open SpareCopies (Linear Vec Op scale plus)

namespace Flow
open PackedHistory (History)
open Physical (basis spread Step Separate Isolated)
variable {L H : Dots} {F G : Shapes s} {jobs : List Job} {P : Plan s jobs F G}
  {f : Flow K s H P L} {h : History (jobs.map Job.batch)} {y : (config I H G).X}
  {addr : (config I L F).X → Option X} {v : Vec K X}

def rows (I : Nat) (L : Dots) (F : Shapes s) :=
  schedule I (L 2) (L 1) (Shape.x ∘ F)

theorem nd (I : Nat) (L : Dots) (F : Shapes s) : (rows I L F).Nodup := schedule_nd ..

def Simulates : {l : List Job} → {F G : Shapes s} → {P : Plan s l F G} →
    {L : Dots} → Flow K s H P L → (I : Nat) → History (l.map Job.batch) →
    (config I H G).X → ((config I L F).X → Option X) → Vec K X → Prop
  | _,_,_,_,_,@Flow.done _ _ _ _ _ _ _ π _ _ ret,_,_,y,p,v =>
      v = Physical.basis (p (ret.wire 2 1 π y))
  | _,_,_,_,_,@Flow.fork _ _ _ _ _ _ _ _ α _ f g,I,h,y,p,v =>
      ∃ (q : _ → Option X) (A : Op K X) (u : Vec K X),
        Step (rows I _ α.start) (rows I (f.leave α h.1) (α.next h.1))
          p q (Test.entry f I α h.1) A ∧
        Simulates (g h.1) I h.2 y q u ∧ v = A u
  | _,_,_,_,_,@Flow.sort _ _ _ _ _ _ _ _ α _ f g,I,h,y,p,v =>
      ∃ (q : _ → Option X) (A : Op K X) (u : Vec K X),
        Step (rows I _ α.start) (rows I (f.leave α h.1) α.finish)
          p q (Test.sortedEntry f I α h.1) A ∧
        Simulates (g h.1) I h.2 y q u ∧ v = A u

theorem Simulates.spread_path (sim : f.Simulates I h y addr v) (hy : y ∈ rows I H G) :
    v = spread (rows I L F) addr (f.path I h y) := by
  induction f generalizing v with
  | @done L F G π perm eq ret =>
    rw [Simulates] at sim
    refine sim.trans ?_
    exact (Physical.spike (p:=addr) (K:=K) (nd I L F)
      (ret.wire_mem 2 1 eq Shape.x hy)).symm
  | @fork j L jobs G α tail f g ih =>
    rw [Simulates] at sim
    obtain ⟨q,A,u,e,next,rfl⟩ := sim
    rw [ih h.1 next hy]
    exact e.total (path I (g h.1) h.2 y)
  | @sort j L jobs G α tail f g ih =>
    rw [Simulates] at sim
    obtain ⟨q,A,u,e,next,rfl⟩ := sim
    rw [ih h.1 next hy]
    exact e.total (path I (g h.1) h.2 y)

theorem Simulates.matrix (sim : f.Simulates I h y addr v) (hy : y ∈ rows I H G) :
    v = spread (rows I L F) addr (((f.compile I).run h).maps.left y) := by
  rw [sim.spread_path hy]
  exact congrArg (spread (rows I L F) addr) (funext fun x => (f.path_eq I h y x).symm)

theorem Simulates.read (sim : f.Simulates I h y addr v) (hy : y ∈ rows I H G)
    {x : (config I L F).X} {z : X} (picked : Isolated (rows I L F) addr x z) :
    v z = ((f.compile I).run h).maps.left y x := by
  rw [sim.matrix hy]
  exact Physical.seen (nd ..) picked _

theorem Simulates.outside (sim : f.Simulates I h y addr v) (hy : y ∈ rows I H G)
    {z : X} (empty : ∀ x ∈ rows I L F, addr x ≠ some z) : v z = 0 := by
  rw [sim.matrix hy]
  exact Physical.unseen empty _

theorem block_entry (select : Selector K) {b : Nat} {pool : Pools}
    (P : Plan s jobs F G) (I : Nat) (pos : 0 < b) (ok : Pooled jobs b L pool)
    (f : Flow K s (returned jobs b L) P L) (picked : select P pos ok = some f)
    (h : History (jobs.map Job.batch)) (y : (config I (returned jobs b L) G).X)
    (hy : y ∈ rows I (returned jobs b L) G) {addr : (config I L F).X → Option X}
    (sim : f.Simulates I h y addr v) {x : (config I L F).X} {z : X}
    (ix : Isolated (rows I L F) addr x z) :
    v z = (((reader select).block P I pos ok).run h).maps.left y x := by
  rw [reader_block select P I pos ok f picked]
  exact sim.read hy ix

end Flow
end
end ThinMatmul.PackedBranch.Parallel
