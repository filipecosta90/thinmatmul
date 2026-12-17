import RouteMatch
import LiveTags

namespace ThinMatmul.LiveCap.Inventory
open PackedBranch (Job Shapes Dots Plan Layout dotU dotW config)
open PackedBranch.Parallel (Flow Relabel Frame Method)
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

abbrev rest := MultiState.remaining (K hm) (dotU j.batch j.sw (frame a u w p e).entry)
    (dotW j.batch j.sw (frame a u w p e).entry) a.rest


theorem axisY (side : j.batch.held = if j.sw then 1 else 2)
    (x : ∀ i, (pre a u w i).Y) (y : ∀ i, (post a u w h i).Y)
    (r t : Fin I × Fin (Q a u w b))
    (i k : (rest a u w p e).Y) (hi : i ∈ (rest a u w p e).ys) (hk : k ∈ (rest a u w p e).ys) :
    let f := frame a u w p e
    let src : Raw s := (r.1.val,(Copies.combine r.2 (take a u w (fun j => (x j).2))).val,i.1.val,
        a.split.join (fun j => (x j).1.val) i.2)
    let dst : Raw s := (t.1.val,(Copies.combine t.2 (give a u w h (fun j => (y j).2))).val,k.1.val,
        a.split.join (fun j => (y j).1.val) k.2)
    Test.AtRow f I a h (Test.turned j.sw src) (Test.turned j.sw dst)
      ((List.ofFn (fun l => ((u.split.routed u.pos (active a w l)).step
        (PackedBranch.Parallel.Split.bits a.active h l)).maps.right (y l) (x l))).prod *
        MultiTensor.delta t r * MultiTensor.delta k i) := by
  intro f src dst
  apply Test.active_right f I a h side
  have act := Test.sheet_right u.split u.pos a.active (active a w)
    (Nat.le_of_eq f.entry_eq.symm) a.split a.rest h y x t r k i hk hi
  refine ⟨_,act.1,_,act.2.1,?_,?_,act.2.2⟩
  · obtain ⟨hx,tx⟩ := beforeY a u w x
    change Test.raw (a.split.combineY (PackedBranch.Parallel.Stack.castDot (Nat.le_of_eq f.entry_eq.symm) ((incoming a u w).sendY
      (PackedBranch.Parallel.packY _ (T:=pre a u w) x,r)),i)) = src
    simp only [Test.raw,MultiState.Split.combineY,PackedBranch.Parallel.Stack.sendY,PackedBranch.Parallel.Stack.castDot,hx,tx]
    rfl
  · obtain ⟨hy,ty⟩ := afterY a u w h y
    change Test.raw (a.split.combineY ((outgoing a u w h).sendY
      (PackedBranch.Parallel.packY _ (T:=post a u w h) y,t),k)) = dst
    simp only [Test.raw,MultiState.Split.combineY,PackedBranch.Parallel.Stack.sendY,hy,ty]
    rfl



theorem axisX (side : j.batch.held = 0)
    (x : ∀ i, (pre a u w i).X) (y : ∀ i, (post a u w h i).X)
    (r t : Fin I)
    (i k : (rest a u w p e).X) (hi : i ∈ (rest a u w p e).xs) (hk : k ∈ (rest a u w p e).xs) :
    let f := frame a u w p e
    let src : Raw s := (r.val,i.1.val,i.2.1.val,
        a.split.join (fun j => (x j).1.val) i.2.2)
    let dst : Raw s := (t.val,k.1.val,k.2.1.val,
        a.split.join (fun j => (y j).1.val) k.2.2)
    Test.AtRow f I a h (Test.turned j.sw src) (Test.turned j.sw dst)
      ((List.ofFn (fun l => ((u.split.routed u.pos (active a w l)).step
        (PackedBranch.Parallel.Split.bits a.active h l)).maps.left (y l) (x l))).prod *
        MultiTensor.delta t r * MultiTensor.delta k i) := by
  intro f src dst
  apply Test.active_left f I a h side
  have act := Test.sheet_left u.split u.pos a.active (active a w)
    (Nat.le_of_eq f.entry_eq.symm) a.split a.rest h y x t r k i hk hi
  refine ⟨_,act.1,_,act.2.1,?_,?_,act.2.2⟩
  · have hx := beforeX a u w x
    change Test.raw (a.split.combineX ((incoming a u w).sendX
      (PackedBranch.Parallel.packX _ (T:=pre a u w) x,r),i)) = src
    simp only [Test.raw,MultiState.Split.combineX,PackedBranch.Parallel.Stack.sendX,hx]
    rfl
  · have hy := afterX a u w h y
    change Test.raw (a.split.combineX ((outgoing a u w h).sendX
      (PackedBranch.Parallel.packX _ (T:=post a u w h) y,t),k)) = dst
    simp only [Test.raw,MultiState.Split.combineX,PackedBranch.Parallel.Stack.sendX,hy]
    rfl


theorem axisZ (side : j.batch.held = if j.sw then 2 else 1)
    (x : ∀ i, (pre a u w i).Z) (y : ∀ i, (post a u w h i).Z)
    (r t : Fin I × Fin (Q a u w b))
    (i k : (rest a u w p e).Z) (hi : i ∈ (rest a u w p e).zs) (hk : k ∈ (rest a u w p e).zs) :
    let f := frame a u w p e
    let src : Raw s := (r.1.val,i.1.val,(Copies.combine r.2 (take a u w (fun j => (x j).2))).val,
        a.split.join (fun j => (x j).1.val) i.2)
    let dst : Raw s := (t.1.val,k.1.val,(Copies.combine t.2 (give a u w h (fun j => (y j).2))).val,
        a.split.join (fun j => (y j).1.val) k.2)
    Test.AtRow f I a h (Test.turned j.sw src) (Test.turned j.sw dst)
      ((List.ofFn (fun l => ((u.split.routed u.pos (active a w l)).step
        (PackedBranch.Parallel.Split.bits a.active h l)).maps.out (y l) (x l))).prod *
        MultiTensor.delta t r * MultiTensor.delta k i) := by
  intro f src dst
  apply Test.active_out f I a h side
  have act := Test.sheet_out u.split u.pos a.active (active a w)
    (Nat.le_of_eq f.entry_eq.symm) a.split a.rest h y x t r k i hk hi
  refine ⟨_,act.1,_,act.2.1,?_,?_,act.2.2⟩
  · obtain ⟨hx,tx⟩ := beforeZ a u w x
    change Test.raw (a.split.combineZ (PackedBranch.Parallel.Stack.castDot (Nat.le_of_eq f.entry_eq.symm) ((incoming a u w).sendZ
      (PackedBranch.Parallel.packZ _ (T:=pre a u w) x,r)),i)) = src
    simp only [Test.raw,MultiState.Split.combineZ,PackedBranch.Parallel.Stack.sendZ,PackedBranch.Parallel.Stack.castDot,hx,tx]
    rfl
  · obtain ⟨hy,ty⟩ := afterZ a u w h y
    change Test.raw (a.split.combineZ ((outgoing a u w h).sendZ
      (PackedBranch.Parallel.packZ _ (T:=post a u w h) y,t),k)) = dst
    simp only [Test.raw,MultiState.Split.combineZ,PackedBranch.Parallel.Stack.sendZ,hy,ty]
    rfl


end
end ThinMatmul.LiveCap.Inventory
