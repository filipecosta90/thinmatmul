import RouteLocated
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

theorem entryX (side : j.batch.held = 0)
    (x y : Fin j.batch.s → Fin (j.a+1)) (r t : Fin I)
    (i k : (rest a u w p e).X) (hi : i ∈ (rest a u w p e).xs) (hk : k ∈ (rest a u w p e).xs) :
    let src : Raw s := (r.val,i.1.val,i.2.1.val,a.split.join (fun l => (x l).val) i.2.2)
    let dst : Raw s := (t.val,k.1.val,k.2.1.val,a.split.join (fun l => (y l).val) k.2.2)
    Located a u w p e h I (Test.turned j.sw src) (Test.turned j.sw dst)
      ((List.ofFn (fun l => ((u.split.routed u.pos (active a w l)).step
        (Split.bits a.active h l)).maps.left (y l,()) (x l,()))).prod *
        MultiTensor.delta t r * MultiTensor.delta k i) :=
  whereX a u w p e h _ _ side
    (axisX a u w p e h side (fun l => (x l,())) (fun l => (y l,())) r t i k hi hk)


abbrev InY (_a : Layout s j) :=
  Fin j.batch.s → Fin (j.b+j.r)
abbrev OutY (a : Layout s j) (h : Rank j.batch) :=
  ∀ l, Fin (if Split.bits a.active h l then j.c+j.a else j.b)

def localY (old : Input P u w) (new : Output P a u w h)
    (x : InY a) (y : OutY a h) (l : Fin j.batch.s) :=
  ((u.split.routed u.pos (active a w l)).step (Split.bits a.active h l)).maps.right
    (y l,new.1.2.2 l,(divide a u w h new.2).1 l)
    (x l,(prepare P a u w old).2 l)

theorem entryY (side : j.batch.held = if j.sw then 1 else 2)
    (old : Input P u w) (new : Output P a u w h) (x : InY a) (y : OutY a h)
    (r t : Fin I)
    (i k : (rest a u w p e).Y) (hi : i ∈ (rest a u w p e).ys) (hk : k ∈ (rest a u w p e).ys) :
    let src : Raw s := (r.val,(e old).val,i.1.val,
        a.split.join (fun l => (x l).val) i.2)
    let dst : Raw s := (t.val,(result a u w p e h new).val,k.1.val,
        a.split.join (fun l => (y l).val) k.2)
    Located a u w p e h I (Test.turned j.sw src) (Test.turned j.sw dst)
      ((List.ofFn (localY a u w h old new x y)).prod *
        MultiTensor.delta (t,passive a u w p
          (new.1.1,fun i => (new.1.2.1 i,(divide a u w h new.2).2 i)))
          (r,passive a u w p (prepare P a u w old).1) * MultiTensor.delta k i) := by
  intro src dst
  apply whereY a u w p e h r.val i.1.val old (a.split.join (fun l => (x l).val) i.2) _ side
  exact axisY a u w p e h side (fun l => (x l,(prepare P a u w old).2 l))
    (fun l => (y l,new.1.2.2 l,(divide a u w h new.2).1 l))
    (r,passive a u w p (prepare P a u w old).1)
    (t,passive a u w p (new.1.1,fun i => (new.1.2.1 i,(divide a u w h new.2).2 i)))
    i k hi hk


abbrev InZ (_a : Layout s j) :=
  Fin j.batch.s → Fin (j.b+j.r+j.a)
abbrev OutZ (a : Layout s j) (h : Rank j.batch) :=
  ∀ l, Fin (if Split.bits a.active h l then j.c else j.b+j.a)

def localZ (old : Input P u w) (new : Output P a u w h)
    (x : InZ a) (y : OutZ a h) (l : Fin j.batch.s) :=
  ((u.split.routed u.pos (active a w l)).step (Split.bits a.active h l)).maps.out
    (y l,new.1.2.2 l,(divide a u w h new.2).1 l)
    (x l,(prepare P a u w old).2 l)

theorem entryZ (side : j.batch.held = if j.sw then 2 else 1)
    (old : Input P u w) (new : Output P a u w h) (x : InZ a) (y : OutZ a h)
    (r t : Fin I)
    (i k : (rest a u w p e).Z) (hi : i ∈ (rest a u w p e).zs) (hk : k ∈ (rest a u w p e).zs) :
    let src : Raw s := (r.val,i.1.val,(e old).val,
        a.split.join (fun l => (x l).val) i.2)
    let dst : Raw s := (t.val,k.1.val,(result a u w p e h new).val,
        a.split.join (fun l => (y l).val) k.2)
    Located a u w p e h I (Test.turned j.sw src) (Test.turned j.sw dst)
      ((List.ofFn (localZ a u w h old new x y)).prod *
        MultiTensor.delta (t,passive a u w p
          (new.1.1,fun i => (new.1.2.1 i,(divide a u w h new.2).2 i)))
          (r,passive a u w p (prepare P a u w old).1) * MultiTensor.delta k i) := by
  intro src dst
  apply whereZ a u w p e h r.val i.1.val old (a.split.join (fun l => (x l).val) i.2) _ side
  exact axisZ a u w p e h side (fun l => (x l,(prepare P a u w old).2 l))
    (fun l => (y l,new.1.2.2 l,(divide a u w h new.2).1 l))
    (r,passive a u w p (prepare P a u w old).1)
    (t,passive a u w p (new.1.1,fun i => (new.1.2.1 i,(divide a u w h new.2).2 i)))
    i k hi hk


end
end ThinMatmul.LiveCap.Inventory
