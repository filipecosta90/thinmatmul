import RouteFace

/-! Exact X entry along an arbitrary routed plan. At a node the
lookup of each packed address is zero on an unmatched row. On
a matched pair of rows, the value is a product of the one-root
entries and Kronecker tests on the untouched coordinates.
Summation occurs only between chronological nodes. -/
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

variable {j : Job} {L H : Dots} (z : Method K j)
  (α : Layout s j)
  (u : Fin j.batch.s → Nat) (room : Q*z.cost u ≤ L j.batch.held)

omit [CommRing K] in
private theorem congrArg₂ {x y a b : K} (f : K → K → K) (e : x = y) (h : a = b) :
    f x a = f y b := by subst x a; rfl

namespace Test

theorem inj (p : Relabel L H) (i k : Fin 3) {π : Fin s → Fin s}
    (perm : Interpolate.Reorders π) : Function.Injective (p.wire i k (I:=I) π) := by
  intro x y h
  simp only [Relabel.wire,Prod.mk.injEq,Relabel.send_same] at h
  refine Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 ?_))
  funext k
  obtain ⟨i,rfl⟩ := PackedBranch.onto perm k
  exact congrFun h.2.2.2 i

def entry (f : Frame K j L) (I : Nat) (α : Layout s j) (q : Rank j.batch)
    (y : (config I (f.leave α q) (α.next q)).X)
    (x : (config I L α.start).X) :=
  read ((config I f.entry α.start).tensor K).xs (f.openAt.wire 2 1 id) x
    ((focus f I α q).left y)

theorem entry_eq (f : Frame K j L) (I : Nat) (α : Layout s j) (q : Rank j.batch)
    (y : (config I (f.leave α q) (α.next q)).X) (x : (config I L α.start).X) :
    ((f.step I α).step q).maps.left y x = entry f I α q y x := by
  refine Eq.trans ?_ (reindex _ ((config I f.entry α.start).distinct (K:=K)).1 (f.openAt.wire 2 1 id)
    (inj (π:=(id : Fin s → Fin s)) f.openAt 2 1 (by simp [Interpolate.Reorders])) x ((focus f I α q).left y))
  unfold Frame.step Restriction.thenDo Maps.comp
  dsimp only
  rw [focus_eq f I α q]
  apply congr_sum
  intro t _
  exact congrArg (_ * ·) (same_delta _ _)

def sortAt (α : Layout s j) (q : Rank j.batch) :=
  (ClockPlan.root_order (ClockPlan.perm_next α q)).choose

def sortedEntry (f : Frame K j L) (I : Nat) (α : Layout s j) (q : Rank j.batch)
    (y : (config I (f.leave α q) α.finish).X)
    (x : (config I L α.start).X) :=
  let loc := wire (Nat.le_refl _) (Nat.le_refl _) (sortAt α q) y
  if loc ∈ ((config I (f.leave α q) (α.next q)).tensor K).xs
  then entry f I α q loc x else 0

theorem evalAt [DecidableEq X] (l : List X) (nd : l.Nodup) (x : X) (g : X → K) :
    sumOn l (fun t => delta x t * g t) = if x ∈ l then g x else 0 := by
  split
  · rename_i h
    exact pick l nd x h g
  · rename_i h
    apply PackedRestriction.vanish
    intro t ht
    have ne : x ≠ t := fun e => h (e.symm ▸ ht)
    simp [delta,ne,Semiring.zero_mul]

theorem sortedEntry_eq (f : Frame K j L) (I : Nat) (α : Layout s j) (q : Rank j.batch)
    (y : (config I (f.leave α q) α.finish).X) (x : (config I L α.start).X) :
    ((f.sorted I α).step q).maps.left y x = sortedEntry f I α q y x := by
  let loc := wire (Nat.le_refl _) (Nat.le_refl _) (sortAt α q) y
  refine Eq.trans ?_ ((evalAt _ ((config I (f.leave α q) (α.next q)).distinct (K:=K)).1
    loc (fun t => entry f I α q t x)).trans ?_)
  case refine_2 =>
    unfold sortedEntry
    dsimp only [loc]
    exact @ite_cond_congr K _ _ ?_ ?_ _ _ rfl
  apply congr_sum
  intro t _
  exact congrArg₂ (· * ·) (same_delta _ _) (entry_eq f I α q t x)

end Test

namespace Flow
open PackedHistory (History)
open Test (entry sortedEntry)
variable {F G : Shapes s} {jobs : List Job} {P : Plan s jobs F G}

def path (I : Nat) : {l : List Job} → {F G : Shapes s} → {P : Plan s l F G} →
    {L : Dots} → Flow K s H P L → History (l.map Job.batch) →
    (config I H G).X → (config I L F).X → K
  | _,_,_,_,_,@Flow.done _ _ _ _ _ _ _ π _ _ ret,_,y,x =>
      delta (ret.wire 2 1 π y) x
  | _,_,_,_,_,@Flow.fork _ _ _ _ _ _ _ _ α _ f g,h,y,x =>
      sumOn ((config I (f.leave α h.1) (α.next h.1)).tensor K).xs fun t =>
        path I (g h.1) h.2 y t * entry f I α h.1 t x
  | _,_,_,_,_,@Flow.sort _ _ _ _ _ _ _ _ α _ f g,h,y,x =>
      sumOn ((config I (f.leave α h.1) α.finish).tensor K).xs fun t =>
        path I (g h.1) h.2 y t * sortedEntry f I α h.1 t x

theorem path_eq (f : Flow K s H P L) (I : Nat) (h : History (jobs.map Job.batch))
    (y : (config I H G).X) (x : (config I L F).X) :
    ((f.compile I).run h).maps.left y x = f.path I h y x := by
  induction f with
  | done ret =>
    rw [compile,path]
    exact Test.same_delta _ _
  | @fork j L jobs G α tail f g ih =>
    rw [compile,path]
    apply congr_sum
    intro t _
    exact congrArg₂ (· * ·) (ih h.1 h.2 y t) (Test.entry_eq f I α h.1 t x)
  | @sort j L jobs G α tail f g ih =>
    rw [compile,path]
    apply congr_sum
    intro t _
    exact congrArg₂ (· * ·) (ih h.1 h.2 y t) (Test.sortedEntry_eq f I α h.1 t x)

theorem reader_left (select : Selector K) {b : Nat} {pool : Pools}
    (P : Plan s jobs F G) (I : Nat) (pos : 0 < b) (ok : Pooled jobs b L pool)
    (f : Flow K s (returned jobs b L) P L) (picked : select P pos ok = some f)
    (h : History (jobs.map Job.batch)) (y : (config I (returned jobs b L) G).X)
    (x : (config I L F).X) :
    (((reader select).block P I pos ok).run h).maps.left y x = f.path I h y x := by
  rw [reader_block select P I pos ok f picked]
  exact path_eq f I h y x

end Flow
end
end ThinMatmul.PackedBranch.Parallel
