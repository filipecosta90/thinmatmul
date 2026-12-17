import RouteRowsLive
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

theorem before_eq (l : Fin 3) (off : l ≠ j.batch.held) :
    (frame a u w p e).entry l = V l := by
  simp [Frame.entry,PackedBranch.place,off]

theorem after_side_eq (l : Fin 3) (off : l ≠ j.batch.held) :
    (frame a u w p e).entry l = (frame a u w p e).leave a h l := by
  simp [Frame.entry,Frame.leave,PackedBranch.place,off]

theorem held_dot (x y : Fin j.batch.s → Fin (j.a+1)) :
    (List.ofFn (fun l => ((u.split.routed u.pos (active a w l)).step
        (Split.bits a.active h l)).maps.left (y l,()) (x l,()))).prod =
        MultiTensor.delta y x := by
  refine Eq.trans ?_ ((MultiState.indicator_prod (K:=K hm) (fun i => y i = x i)).trans ?_)
  · congr 2
    funext i
    rw [Split.wired_left]
    simp [MultiTensor.delta]
  · simp [MultiTensor.delta,funext_iff]


theorem allX (side : j.batch.held = 0)
    (v : (config I V a.start).X) (hv : v ∈ Flow.rows I V a.start)
    (z : (config I ((frame a u w p e).leave a h) (a.next h)).X)
    (hz : z ∈ Flow.rows I ((frame a u w p e).leave a h) (a.next h)) :
    ∃ (x y : Fin j.batch.s → Fin (j.a+1))
      (r t : Fin I) (i k : (rest a u w p e).X),
      i ∈ (rest a u w p e).xs ∧ k ∈ (rest a u w p e).xs ∧
      Test.raw v = Test.turned j.sw (r.val,i.1.val,i.2.1.val,a.split.join (fun l => (x l).val) i.2.2) ∧
      Test.raw z = Test.turned j.sw (t.val,k.1.val,k.2.1.val,
        a.split.join (fun l => (y l).val) k.2.2) ∧
      Test.entry (frame a u w p e) I a h z v =
        MultiTensor.delta y x * MultiTensor.delta t r * MultiTensor.delta k i := by
  obtain ⟨x,r,i,hi,src⟩ := rowsX a u w p e side (before_eq a u w p e) 
    (MultiState.parent j.batch.s j.a j.b j.r) v hv
  obtain ⟨y,t,k,hk,dst⟩ := rowsX a u w p e side (after_side_eq a u w p e h) 
    (MultiState.child j.a j.b j.c (a.active.labels h)) z hz

  refine ⟨x,y,r,t,i,k,hi,hk,src,dst,?_⟩
  refine (entryX a u w p e h side x y r t i k hi hk v z src dst).trans ?_
  exact congrArg (fun z => z * MultiTensor.delta t r * MultiTensor.delta k i) (held_dot a u w h x y)


theorem allY (side : j.batch.held = if j.sw then 1 else 2)
    (v : (config I V a.start).X) (hv : v ∈ Flow.rows I V a.start)
    (z : (config I ((frame a u w p e).leave a h) (a.next h)).X)
    (hz : z ∈ Flow.rows I ((frame a u w p e).leave a h) (a.next h)) :
    ∃ (old : Input P u w) (new : Output P a u w h) (x : InY a) (y : OutY a h)
      (r t : Fin I) (i k : (rest a u w p e).Y),
      i ∈ (rest a u w p e).ys ∧ k ∈ (rest a u w p e).ys ∧
      Test.raw v = Test.turned j.sw (r.val,(e old).val,i.1.val,a.split.join (fun l => (x l).val) i.2) ∧
      Test.raw z = Test.turned j.sw (t.val,(result a u w p e h new).val,k.1.val,
        a.split.join (fun l => (y l).val) k.2) ∧
      Test.entry (frame a u w p e) I a h z v =
        (List.ofFn (localY a u w h old new x y)).prod *
        MultiTensor.delta (t,passive a u w p
          (new.1.1,fun i => (new.1.2.1 i,(divide a u w h new.2).2 i)))
          (r,passive a u w p (prepare P a u w old).1) * MultiTensor.delta k i := by
  obtain ⟨old,x,r,i,hi,src⟩ := rowsY a u w p e side (before_eq a u w p e) e 
    (MultiState.parent j.batch.s j.a j.b j.r) v hv
  obtain ⟨new,y,t,k,hk,dst⟩ := rowsY a u w p e side (after_side_eq a u w p e h) (result a u w p e h)
    (MultiState.child j.a j.b j.c (a.active.labels h)) z hz
  have dim : (MultiState.child j.a j.b j.c (a.active.labels h)).y =
      (fun i => if Split.bits a.active h i then j.c+j.a else j.b) := by
    funext t; simp [MultiState.child,Interpolate.sourceLength,Split.bits]
  let out := fun i => Fin.cast (congrFun dim i) (y i)
  refine ⟨old,new,x,out,r,t,i,k,hi,hk,src,dst,?_⟩
  exact entryY a u w p e h side old new x out r t i k hi hk v z src dst


theorem allZ (side : j.batch.held = if j.sw then 2 else 1)
    (v : (config I V a.start).X) (hv : v ∈ Flow.rows I V a.start)
    (z : (config I ((frame a u w p e).leave a h) (a.next h)).X)
    (hz : z ∈ Flow.rows I ((frame a u w p e).leave a h) (a.next h)) :
    ∃ (old : Input P u w) (new : Output P a u w h) (x : InZ a) (y : OutZ a h)
      (r t : Fin I) (i k : (rest a u w p e).Z),
      i ∈ (rest a u w p e).zs ∧ k ∈ (rest a u w p e).zs ∧
      Test.raw v = Test.turned j.sw (r.val,i.1.val,(e old).val,a.split.join (fun l => (x l).val) i.2) ∧
      Test.raw z = Test.turned j.sw (t.val,k.1.val,(result a u w p e h new).val,
        a.split.join (fun l => (y l).val) k.2) ∧
      Test.entry (frame a u w p e) I a h z v =
        (List.ofFn (localZ a u w h old new x y)).prod *
        MultiTensor.delta (t,passive a u w p
          (new.1.1,fun i => (new.1.2.1 i,(divide a u w h new.2).2 i)))
          (r,passive a u w p (prepare P a u w old).1) * MultiTensor.delta k i := by
  obtain ⟨old,x,r,i,hi,src⟩ := rowsZ a u w p e side (before_eq a u w p e) e 
    (MultiState.parent j.batch.s j.a j.b j.r) v hv
  obtain ⟨new,y,t,k,hk,dst⟩ := rowsZ a u w p e side (after_side_eq a u w p e h) (result a u w p e h)
    (MultiState.child j.a j.b j.c (a.active.labels h)) z hz
  have dim : (MultiState.child j.a j.b j.c (a.active.labels h)).z =
      (fun i => if Split.bits a.active h i then j.c else j.b+j.a) := by
    funext t; simp [MultiState.child,Interpolate.targetLength,Split.bits]
  let out := fun i => Fin.cast (congrFun dim i) (y i)
  refine ⟨old,new,x,out,r,t,i,k,hi,hk,src,dst,?_⟩
  exact entryZ a u w p e h side old new x out r t i k hi hk v z src dst

end
end ThinMatmul.LiveCap.Inventory
