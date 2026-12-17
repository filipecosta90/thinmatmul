import RouteSimulates

/-! Zero-extension at the entry to a routed block. The covered set
only needs the rows that survive the initial reindexing. -/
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

def Kept : {l : List Job} → {F G : Shapes s} → {P : Plan s l F G} →
    {L : Dots} → Flow K s H P L → (I : Nat) → (config I L F).X → Prop
  | _,_,_,_,_,@Flow.done _ _ _ _ _ _ G π _ _ ret,I,x =>
      ∃ y ∈ rows I H G, ret.wire 2 1 π y = x
  | _,_,_,_,_,@Flow.fork _ _ _ _ _ _ _ _ α _ f _,I,x =>
      ∃ t ∈ rows I f.entry α.start, f.openAt.wire 2 1 id t = x
  | _,_,_,_,_,@Flow.sort _ _ _ _ _ _ _ _ α _ f _,I,x =>
      ∃ t ∈ rows I f.entry α.start, f.openAt.wire 2 1 id t = x

theorem outside {x : (config I L F).X} (f : Flow K s H P L)
    (h : History (jobs.map Job.batch)) (hy : y ∈ rows I H G)
    (bad : ¬ f.Kept I x) : ((f.compile I).run h).maps.left y x = 0 := by
  rw [path_eq]
  cases f with
  | @done L F G π perm eq ret =>
    rw [Kept] at bad
    rw [path]
    unfold MultiTensor.delta
    exact ite_eq_right fun e => bad ⟨y,hy,e⟩
  | @fork j L jobs G α tail f g =>
    rw [Kept] at bad
    rw [path]
    apply PackedRestriction.vanish
    intro t _
    exact (congrArg (_ * ·) (Test.miss bad ((Test.focus f I α h.1).left t))).trans
      (Semiring.mul_zero _)
  | @sort j L jobs G α tail f g =>
    rw [Kept] at bad
    rw [path]
    apply PackedRestriction.vanish
    intro t _
    simp only [Test.sortedEntry]
    split
    · exact (congrArg (_ * ·) (Test.miss bad ((Test.focus f I α h.1).left _))).trans
        (Semiring.mul_zero _)
    · exact Semiring.mul_zero _

def sample (addr : Y → Option X) (v : Vec K X) (y : Y) :=
  match addr y with
  | some t => v t
  | none => 0

theorem Simulates.all_rows (sim : f.Simulates I h y addr v) (hy : y ∈ rows I H G)
    (sep : Separate (rows I L F) addr)
    (cover : ∀ x ∈ rows I L F, f.Kept I x → addr x ≠ none)
    (x : (config I L F).X) (hx : x ∈ rows I L F) :
    sample addr v x = ((f.compile I).run h).maps.left y x := by
  unfold sample
  cases e : addr x with
  | none => exact (Flow.outside f h hy (fun h => cover x hx h e)).symm
  | some z => exact sim.read hy (sep x hx z e)

theorem block_matrix (select : Selector K) {b : Nat} {pool : Pools}
    (P : Plan s jobs F G) (I : Nat) (pos : 0 < b) (ok : Pooled jobs b L pool)
    (f : Flow K s (returned jobs b L) P L) (picked : select P pos ok = some f)
    (h : History (jobs.map Job.batch)) (y : (config I (returned jobs b L) G).X)
    (hy : y ∈ rows I (returned jobs b L) G) {addr : (config I L F).X → Option X}
    (sim : f.Simulates I h y addr v) (sep : Separate (rows I L F) addr)
    (cover : ∀ x ∈ rows I L F, f.Kept I x → addr x ≠ none)
    (x : (config I L F).X) (hx : x ∈ rows I L F) :
    sample addr v x = (((reader select).block P I pos ok).run h).maps.left y x := by
  rw [reader_block select P I pos ok f picked]
  exact sim.all_rows hy sep cover x hx

end Flow
end
end ThinMatmul.PackedBranch.Parallel
