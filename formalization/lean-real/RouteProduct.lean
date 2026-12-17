import RouteStep
import RouteCell
namespace ThinMatmul.LiveCap.Inventory
open PackedBranch (Job Shapes Dots Plan Layout dotU dotW config)
open PackedBranch.Parallel.Test (Raw)
open IntegralAlgebra (K)
open PackedHistory (Rank)
open PackedBranch.Parallel
open scoped Classical
noncomputable section
variable {m n d s : ℕ} {hm : 0 < m} {j : Job}
  {V : Dots} {P : Type} {I b : ℕ}
  (a : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ)
  (p : P ≃ Fin b) (e : Input P u w ≃ Fin (V j.batch.held)) (h : Rank j.batch)

open SpareCopies (Vec Op)
open Physical (Step Separate basis)
variable {X Y : Type}

def still (old : Input P u w) (new : Output P a u w h) : Prop :=
  (new.1.1,fun i => (new.1.2.1 i,(divide a u w h new.2).2 i)) =
    (prepare P a u w old).1

def Same (old : Input P u w) (new : Output P a u w h)
    (r t : Fin I) (i k : Y) : Prop :=
  t = r ∧ still a u w h old new ∧ k = i

abbrev Cells (a : Layout s j) (h : Rank j.batch) :=
  ∀ l, Cell (Split.bits a.active h l)

def reading (a : Layout s j) (h : Rank j.batch) (R : Type) [Lean.Grind.CommRing R]
    (c : Cells a h) : R :=
  (List.ofFn fun l => (c l).value R).prod

theorem tested {R : Type} [Lean.Grind.CommRing R] {Y Z : Type}
    [DecidableEq Y] [DecidableEq Z] (v : R) (x y : Y) (z t : Z)
    {Q : Prop} [Decidable Q] (eq : Q ↔ x = y ∧ z = t) :
    v * MultiTensor.delta x y * MultiTensor.delta z t = if Q then v else 0 := by
  unfold MultiTensor.delta
  by_cases same : Q
  · obtain ⟨a,b⟩ := eq.mp same
    rw [ite_eq_left a,ite_eq_left b,ite_eq_left same,
      Lean.Grind.Semiring.mul_one,Lean.Grind.Semiring.mul_one]
  · rw [ite_eq_right same]
    by_cases hit : x = y
    · rw [ite_eq_right (show z ≠ t from fun h => same (eq.mpr ⟨hit,h⟩))]
      exact Lean.Grind.Semiring.mul_zero _
    rw [ite_eq_right hit,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.zero_mul]

theorem same_test (old : Input P u w) (new : Output P a u w h)
    (r t : Fin I) (i k : Y) :
    Same a u w h old new r t i k ↔
    (t,passive a u w p (new.1.1,fun j => (new.1.2.1 j,(divide a u w h new.2).2 j))) =
    (r,passive a u w p (prepare P a u w old).1) ∧ k = i := by
  rw [Prod.mk.injEq,Equiv.apply_eq_iff_eq, and_assoc]
  rfl

def matchedY (old : Input P u w) (new : Output P a u w h)
    (x : InY a) (y : OutY a h) (c : Cells a h) :=
  ∀ l, (c l).MatchY u (active a w l)
    (y l,new.1.2.2 l,(divide a u w h new.2).1 l)
    (x l,(prepare P a u w old).2 l)

def ObserveY (old : Input P u w) (new : Output P a u w h)
    (x : InY a) (y : OutY a h) (r t : Fin I) (i k : Y) (v : K hm) : Prop :=
  if Same a u w h old new r t i k then
    ∃ c : Cells a h, matchedY a u w h old new x y c ∧
      (∀ l, (c l).fixed) ∧ v = reading a h (K hm) c
  else v = 0

theorem observeY (old : Input P u w) (new : Output P a u w h)
    (x : InY a) (y : OutY a h) (r t : Fin I) (i k : Y) (v : K hm)
    (see : ObserveY a u w h old new x y r t i k v) :
    v = if Same a u w h old new r t i k then
       (List.ofFn (localY a u w h old new x y)).prod else 0 := by
  unfold ObserveY at see
  split at see
  · rename_i hit
    obtain ⟨c,ok,fix,rfl⟩ := see
    rw [ite_eq_left hit,reading]
    congr 2
    funext l
    exact ((c l).valueY u _ _ (ok l)).trans (ite_eq_left (fix l))
  · rename_i miss
    exact see.trans (ite_eq_right miss).symm

def ViewY
    (addr : (config I V a.start).X → Option X)
    (q : (config I ((frame a u w p e).leave a h) (a.next h)).X → Option X)
    (A : Op (K hm) X) : Prop :=
  ∀ (old : Input P u w) (new : Output P a u w h) (x : InY a) (y : OutY a h)
    (r t : Fin I) (i k : (rest a u w p e).Y),
    i ∈ (rest a u w p e).ys → k ∈ (rest a u w p e).ys →
    ∀ v ∈ Flow.rows I V a.start,
    ∀ z ∈ Flow.rows I ((frame a u w p e).leave a h) (a.next h),
    Test.raw v = Test.turned j.sw (r.val,(e old).val,i.1.val,
      a.split.join (fun l => (x l).val) i.2) →
    Test.raw z = Test.turned j.sw (t.val,(result a u w p e h new).val,k.1.val,
      a.split.join (fun l => (y l).val) k.2) →
    ∀ b, addr v = some b →
      ObserveY a u w h old new x y r t i k (A (basis (q z)) b)

theorem stepY (side : j.batch.held = if j.sw then 1 else 2)
    (addr : (config I V a.start).X → Option X)
    (q : (config I ((frame a u w p e).leave a h) (a.next h)).X → Option X)
    (A : Op (K hm) X) (lin : SpareCopies.Linear A)
    (sep : Separate (Flow.rows I V a.start) addr)
    (off : ∀ z ∈ Flow.rows I ((frame a u w p e).leave a h) (a.next h),
      ∀ b, (∀ v ∈ Flow.rows I V a.start, addr v ≠ some b) → A (basis (q z)) b = 0)
    (onRows : ViewY a u w p e h addr q A) :
    Step (Flow.rows I V a.start) (Flow.rows I ((frame a u w p e).leave a h) (a.next h))
      addr q (Test.entry (frame a u w p e) I a h) A := by
  refine Physical.at_points lin (Flow.nd ..) sep ?_ off
  intro z hz v hv b hit
  obtain ⟨old,new,x,y,r,t,i,k,hi,hk,src,dst,mx⟩ :=
    allY a u w p e h side v hv z hz
  have seen := onRows old new x y r t i k hi hk v hv z hz src dst b hit
  rw [mx,tested _ _ _ _ _ (same_test a u w p h old new r t i k)]
  exact observeY a u w h old new x y r t i k _ seen


def matchedZ (old : Input P u w) (new : Output P a u w h)
    (x : InZ a) (y : OutZ a h) (c : Cells a h) :=
  ∀ l, (c l).MatchZ u (active a w l)
    (y l,new.1.2.2 l,(divide a u w h new.2).1 l)
    (x l,(prepare P a u w old).2 l)

def ObserveZ (old : Input P u w) (new : Output P a u w h)
    (x : InZ a) (y : OutZ a h) (r t : Fin I) (i k : Y) (v : K hm) : Prop :=
  if Same a u w h old new r t i k then
    ∃ c : Cells a h, matchedZ a u w h old new x y c ∧
      (∀ l, (c l).fixed) ∧ v = reading a h (K hm) c
  else v = 0

theorem observeZ (old : Input P u w) (new : Output P a u w h)
    (x : InZ a) (y : OutZ a h) (r t : Fin I) (i k : Y) (v : K hm)
    (see : ObserveZ a u w h old new x y r t i k v) :
    v = if Same a u w h old new r t i k then
       (List.ofFn (localZ a u w h old new x y)).prod else 0 := by
  unfold ObserveZ at see
  split at see
  · rename_i hit
    obtain ⟨c,ok,fix,rfl⟩ := see
    rw [ite_eq_left hit,reading]
    congr 2
    funext l
    exact ((c l).valueZ u _ _ (ok l)).trans (ite_eq_left (fix l))
  · rename_i miss
    exact see.trans (ite_eq_right miss).symm

def ViewZ
    (addr : (config I V a.start).X → Option X)
    (q : (config I ((frame a u w p e).leave a h) (a.next h)).X → Option X)
    (A : Op (K hm) X) : Prop :=
  ∀ (old : Input P u w) (new : Output P a u w h) (x : InZ a) (y : OutZ a h)
    (r t : Fin I) (i k : (rest a u w p e).Z),
    i ∈ (rest a u w p e).zs → k ∈ (rest a u w p e).zs →
    ∀ v ∈ Flow.rows I V a.start,
    ∀ z ∈ Flow.rows I ((frame a u w p e).leave a h) (a.next h),
    Test.raw v = Test.turned j.sw (r.val,i.1.val,(e old).val,
      a.split.join (fun l => (x l).val) i.2) →
    Test.raw z = Test.turned j.sw (t.val,k.1.val,(result a u w p e h new).val,
      a.split.join (fun l => (y l).val) k.2) →
    ∀ b, addr v = some b →
      ObserveZ a u w h old new x y r t i k (A (basis (q z)) b)

theorem stepZ (side : j.batch.held = if j.sw then 2 else 1)
    (addr : (config I V a.start).X → Option X)
    (q : (config I ((frame a u w p e).leave a h) (a.next h)).X → Option X)
    (A : Op (K hm) X) (lin : SpareCopies.Linear A)
    (sep : Separate (Flow.rows I V a.start) addr)
    (off : ∀ z ∈ Flow.rows I ((frame a u w p e).leave a h) (a.next h),
      ∀ b, (∀ v ∈ Flow.rows I V a.start, addr v ≠ some b) → A (basis (q z)) b = 0)
    (onRows : ViewZ a u w p e h addr q A) :
    Step (Flow.rows I V a.start) (Flow.rows I ((frame a u w p e).leave a h) (a.next h))
      addr q (Test.entry (frame a u w p e) I a h) A := by
  refine Physical.at_points lin (Flow.nd ..) sep ?_ off
  intro z hz v hv b hit
  obtain ⟨old,new,x,y,r,t,i,k,hi,hk,src,dst,mx⟩ :=
    allZ a u w p e h side v hv z hz
  have seen := onRows old new x y r t i k hi hk v hv z hz src dst b hit
  rw [mx,tested _ _ _ _ _ (same_test a u w p h old new r t i k)]
  exact observeZ a u w h old new x y r t i k _ seen

end
end ThinMatmul.LiveCap.Inventory
