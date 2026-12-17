import ThinMatmul.StoppedCache

/-! Mixed-radix ports for tensor powers of a simultaneous product.
A single digit splits off at each step. Zero radices have no ports
in positive powers but their zeroth powers still have one. -/
namespace ThinMatmul.PowerDigits
open Lean.Grind ScanCircuit StoppedList GroupedCopies GroupedRect GroupedRect.Combine
universe w

structure Axis (A : Type) (X : Nat → Type) where
  base : Schedule A
  distinct : base.entries.Nodup
  items : ∀ t, Schedule (X t)
  nd : ∀ t, (items t).entries.Nodup
  unit : X 0
  single : ∀ i : X 0, i = unit
  join : ∀ t, A → X t → X (t+1)
  split : ∀ t, X (t+1) → A × X t
  proj : ∀ t i j, split t (join t i j) = (i,j)
  back : ∀ t x, join t (split t x).1 (split t x).2 = x

end ThinMatmul.PowerDigits

namespace ThinMatmul.PowerDigits.Axis
open Lean.Grind ScanCircuit GroupedRect
universe w
variable {A : Type} {X : Nat → Type} {K : Type w} [CommRing K] (a : Axis A X)

def combine (t : Nat) : Renaming (A × X t) (X (t+1)) where
  to p := a.join t p.1 p.2
  back := a.split t
  first p := a.proj t p.1 p.2
  second := a.back t

theorem sum_join (t : Nat) (f : X (t+1) → K) :
    sumOn (a.items (t+1)).entries f =
      sumOn a.base.entries (fun i => sumOn (a.items t).entries (fun j => f (a.join t i j))) := by
  rw [(a.combine t).total (a.base.pair (a.items t)) _
    (Dense.distinct_pair _ _ a.distinct (a.nd _)) (a.nd _)]
  exact MultiTensor.pair_sum _ _ _

theorem unit_list : (a.items 0).entries = [a.unit] := by
  have live := (a.items 0).covers a.unit
  have nd := a.nd 0
  cases e : (a.items 0).entries with
  | nil => rw [e] at live; contradiction
  | cons j l =>
    rw [e] at nd
    have miss := (List.nodup_cons.mp nd).1
    cases l with
    | nil => rw [a.single j]
    | cons k l => exact False.elim (miss (List.mem_cons.mpr
        (Or.inl ((a.single j).trans (a.single k).symm))))

theorem size (t : Nat) : (a.items t).size = a.base.size ^ t := by
  induction t with
  | zero => rw [Schedule.size,a.unit_list]; rfl
  | succ t ih =>
    let s := a.base.pair (a.items t)
    have nd : s.entries.Nodup := Dense.distinct_pair _ _ a.distinct (a.nd _)
    rw [MergeBatch.size_eq _ _ (a.nd _) ((a.combine t).nodup s nd),Nat.pow_succ',← ih]
    change ((a.combine t).schedule s).entries.length = _
    rw [Renaming.schedule,List.length_map]
    exact Schedule.size_pair _ _

theorem join_eq (t : Nat) {i j : A} {x y : X t} :
    a.join t i x = a.join t j y ↔ i = j ∧ x = y := by
  constructor
  · intro h
    have eq := congrArg (a.split t) h
    rwa [a.proj,a.proj,Prod.mk.injEq] at eq
  · rintro ⟨rfl,rfl⟩; rfl

end ThinMatmul.PowerDigits.Axis

namespace ThinMatmul.PowerDigits
open StoppedList GroupedRect.Combine
open Copies (combine major minor)
open MultiTerminal (width_pos)

def wire (r : Nat) : Axis (Fin r) (fun t => Fin (r^t)) where
  base := Schedule.fin r
  distinct := List.nodup_finRange _
  items t := Schedule.fin (r^t)
  nd _ := List.nodup_finRange _
  unit := ⟨0,by simp⟩
  single := by intro i; apply Fin.ext; change i.val = 0; have h : i.val < 1 := i.isLt; omega
  join t i j := Fin.cast Nat.pow_succ'.symm (combine i j)
  split t x :=
    let z : Fin (r*r^t) := Fin.cast Nat.pow_succ' x
    (major (width_pos z) z,minor (width_pos z) z)
  proj := by intro t i j; simp
  back := by intro t x; simp

def block (I x y : Nat) : Axis (Input I x y) (fun t => Input (I^t) (x^t) (y^t)) where
  base := blocks I x y
  distinct := blocks_nd
  items t := blocks (I^t) (x^t) (y^t)
  nd _ := blocks_nd
  unit := ((wire I).unit,(wire x).unit,(wire y).unit)
  single i := Prod.ext ((wire I).single i.1)
    (Prod.ext ((wire x).single i.2.1) ((wire y).single i.2.2))
  join t i j := ((wire I).join t i.1 j.1,(wire x).join t i.2.1 j.2.1,
    (wire y).join t i.2.2 j.2.2)
  split t i :=
    let a := (wire I).split t i.1
    let b := (wire x).split t i.2.1
    let c := (wire y).split t i.2.2
    ((a.1,b.1,c.1),(a.2,b.2,c.2))
  proj := by intro t i j; simp only [Axis.proj]
  back := by intro t i; simp only [Axis.back]

end ThinMatmul.PowerDigits

namespace ThinMatmul.PowerDigits
open StoppedList GroupedCopies MultiTensor OuterBlocks
variable {I x y k : Nat}

theorem target_join (t : Nat)
    (i : Input I x y) (i' : Input (I^t) (x^t) (y^t))
    (j : Input I y k) (j' : Input (I^t) (y^t) (k^t))
    (o : Input I x k) (o' : Input (I^t) (x^t) (k^t)) :
    (Target (I^(t+1)) (x^(t+1)) (y^(t+1)) (k^(t+1))).coeff
      ((block I x y).join t i i') ((block I y k).join t j j') ((block I x k).join t o o') =
    (Target I x y k).coeff i j o * (Target (I^t) (x^t) (y^t) (k^t)).coeff i' j' o' := by
  simp only [Target,simultaneous,Tensor.prod,diag,matrix,delta,block,Axis.join_eq]
  grind

theorem target_zero (i : Input (I^0) (x^0) (y^0)) (j : Input (I^0) (y^0) (k^0))
    (o : Input (I^0) (x^0) (k^0)) :
    (Target (I^0) (x^0) (y^0) (k^0)).coeff i j o = 1 := by
  rw [(block I x y).single i,(block I y k).single j,(block I x k).single o]
  simp only [Target,simultaneous,Tensor.prod,diag,matrix,delta,block]
  grind

end ThinMatmul.PowerDigits
