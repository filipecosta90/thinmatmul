import ThinMatmul.StagedFormula
import ThinMatmul.GroupedRectSelected

/-!
# A list of first forms from a stopped expansion

A cell at depth zero is wired to an input entry or zero. At positive
depth it refers to a shared stored row. A padded zero uses a dummy
ordinary key and a zero vector coefficient. It needs no extra row.
-/
namespace ThinMatmul.StoppedList
open Lean.Grind GradedExpansion IntegralList GroupedCopies GroupedRect.Combine
open ScanCircuit
universe w
variable {K : Type w} [CommRing K] {S : Type} {I x y k r t P n : Nat}

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

structure Data (K : Type w) (S : Type) (I x y k r t P : Nat) where
  plan : Plan K S t P
  slot : Fin r → S
  entry : S → Option (GroupedRect.Combine.Block I x y)
  dummy : GroupedRect.Combine.Block I x y
  cache : List (Nat × S)
  covers : ∀ j s, plan.stored j s → (j,s) ∈ cache
  right : Fin r → GroupedRect.Combine.Block I y k → K
  output : Fin r → GroupedRect.Combine.Block I x k → K

namespace Data
variable (F : Data K S I x y k r t P) [DecidableEq S]

def start (X : GroupedRect.Combine.Block I x y → K) (s : S) := ((F.entry s).map X).getD 0

def initial (i : GroupedRect.Combine.Block I x y) (s : S) : K :=
  F.start (fun j => if i = j then 1 else 0) s

def key (j : Nat) (s : S) : Keys I x y F.cache.length :=
  if j = 0 then .inl ((F.entry s).getD F.dummy)
  else if h : (j,s) ∈ F.cache then
    .inr ⟨F.cache.idxOf (j,s),List.idxOf_lt_length_of_mem h⟩
  else .inl F.dummy

def active (j : Nat) (s : S) : K :=
  if j = 0 ∧ F.entry s = none then 0 else 1

def wires (n : Nat) := (List.finRange r).flatMap fun w =>
  (F.plan.expand n (F.slot w)).map (w, ·)

def origin (n : Nat) (j : Fin (F.wires n).length) := ((F.wires n).get j).1

def scalar (n : Nat) (j : Fin (F.wires n).length) :=
  let z := ((F.wires n).get j).2
  F.active z.depth z.slot * z.coeff

def extra (i : Fin F.cache.length) (a : GroupedRect.Combine.Block I x y) :=
  let q := F.cache.get i
  F.plan.eval (F.initial a) q.1 q.2

def formula (n : Nat) : ListForm K (Target I x y k) (F.wires n).length F.cache.length where
  extra := F.extra
  choose j := let z := ((F.wires n).get j).2
              F.key z.depth z.slot
  right j y := F.scalar n j * F.right (F.origin n j) y
  output j := F.output (F.origin n j)

theorem stop (i : GroupedRect.Combine.Block I x y) (j : Nat) (s : S)
    (hit : j = 0 ∨ F.plan.stored j s) :
    (F.formula n).row (F.key j s) i * F.active j s = F.plan.eval (F.initial i) j s := by
  by_cases h : j = 0
  · subst j
    cases e : F.entry s <;>
      simp [key,active,ListForm.row,Plan.eval,start,initial,e,Semiring.mul_zero,Semiring.mul_one]
    rfl
  have a := F.covers _ _ (hit.resolve_left h)
  rw [key,ite_eq_right h,dite_eq_left a,active,ite_eq_right (fun g => h g.1),
    Semiring.mul_one]
  change F.extra ⟨F.cache.idxOf (j,s),List.idxOf_lt_length_of_mem a⟩ i = _
  simp only [extra,List.get_eq_getElem,List.getElem_idxOf]

omit [DecidableEq S] in
theorem count {m : Nat} (limit : ∀ s, (F.plan.expand n s).length ≤ m) :
    (F.wires n).length ≤ r*m := by
  unfold wires
  rw [List.length_flatMap]
  apply Panel.fin_sum_le
  intro i
  rw [List.length_map]; exact limit _

def native (n : Nat) (i : GroupedRect.Combine.Block I x y) (j : GroupedRect.Combine.Block I y k) (o : GroupedRect.Combine.Block I x k) :=
  sumOn (List.finRange r) fun w =>
    F.plan.eval (F.initial i) n (F.slot w) * F.right w j * F.output w o

theorem coefficient (n : Nat) (i : GroupedRect.Combine.Block I x y) (j : GroupedRect.Combine.Block I y k) (o : GroupedRect.Combine.Block I x k) :
    (F.formula n).coeff i j o = F.native n i j o := by
  let term := fun w : Fin r × Term K S => F.output w.1 o *
    ((F.formula n).row (F.key w.2.depth w.2.slot) i *
     (F.active w.2.depth w.2.slot * w.2.coeff * F.right w.1 j))
  refine (Copies.sum_get (F.wires n) term).trans ?_
  unfold wires
  rw [Copies.sum_join]
  apply congrArg (Plan.sumOn _)
  funext w
  let cache := fun j s => (F.formula n).row (F.key j s) i * F.active j s
  have h := F.plan.product_expansion n (F.slot w) (F.initial i) cache
    (F.stop i) (F.right w j)
  rw [← h]
  generalize F.plan.expand n (F.slot w) = l
  induction l with
  | nil => simp [Semiring.zero_mul]
  | cons z l ih =>
    rw [Plan.sumOn_cons,Plan.sumOn_cons,Semiring.right_distrib,ih]
    apply congrArg (· + _)
    dsimp only [term,cache]
    grind

omit [DecidableEq S] in
theorem linear (X : GroupedRect.Combine.Block I x y → K) (j : Nat) (s : S) :
    sumOn (blocks I x y).entries (fun i => F.plan.eval (F.initial i) j s * X i) =
      F.plan.eval (F.start X) j s := by
  induction j generalizing s with
  | zero =>
    cases h : F.entry s with
    | none =>
      simp only [Plan.eval,initial,start,h,Option.map_none,Option.getD_none,Semiring.zero_mul]
      exact sumOn_zero _
    | some z =>
      simp only [Plan.eval,initial,start,h,Option.map_some,Option.getD_some]
      refine Eq.trans ?_ (MultiTensor.pick _ blocks_nd z ((blocks I x y).covers _) X)
      apply MultiTensor.congr_sum
      intro i _
      simp only [MultiTensor.delta,eq_comm]
  | succ j ih =>
    change sumOn (blocks I x y).entries (fun i =>
      sumOn _ _ * X i) = sumOn _ _
    simp only [
      Copies.mul_out,Semiring.mul_assoc]
    rw [PacketRecovery.packet_swap (fun i z => F.plan.mul j s z *
      (F.plan.eval (F.initial i) j (F.plan.prev j s z) * X i))]
    simp only [ScanCircuit.sumOn_mul]
    exact congrArg (sumOn _) (funext fun z =>
      congrArg (F.plan.mul j s z * ·) (ih _))

end Data
end ThinMatmul.StoppedList
