import ThinMatmul.WindowPartition
import ThinMatmul.WindowOverlap

/-!
# Synchronizing the local computations in a window

Only the timing and charge decisions must agree. Local steps, inner
grades, residue sizes and the constant contribution from unused
digits may all depend on the class.
-/
namespace ThinMatmul.WindowPower
open Lean.Grind Layer
universe u v
variable {K : Type u} {A : Type v} [CommRing A] {X S : Type} {I : X → Type} {P : Nat}
    {g : S → A}

structure Bundle (K : Type u) (P : Nat) {S X : Type} {I : X → Type}
    (g : S → A) (p : Partition S I) where
  ref : X
  grade : ∀ x, I x → A
  offset : X → A
  agrees : ∀ x i, g (p.put x i) = grade x i + offset x
  localRun : ∀ x, Tape K P (grade x)
  depth : ∀ x, (localRun x).steps.length = (localRun ref).steps.length
  timing : ∀ x, (localRun x).inner.map Band.tick = (localRun ref).inner.map Band.tick
  charge : ∀ x, (localRun x).pay = (localRun ref).pay

namespace Bundle
variable {p : Partition S I} (b : Bundle K P g p)
abbrev first := b.localRun b.ref
abbrev Time := Fin b.first.steps.length
abbrev Test := Fin b.first.inner.length

def localStep (j : b.Time) (x : X) := (b.localRun x).steps[j.val]'(by
  exact Nat.lt_of_lt_of_eq j.isLt (b.depth x).symm)

def steps := (List.ofFn b.localStep).map p.step

theorem length : b.steps.length = b.first.steps.length := by
  rw [steps,List.length_map,List.length_ofFn]

theorem at_step (j : Nat) (f : Step K S P) (hf : b.steps[j]? = some f) :
    ∃ h : j < b.first.steps.length, f = p.step (b.localStep ⟨j,h⟩) := by
  rw [steps,List.getElem?_map,List.getElem?_ofFn] at hf
  split at hf
  · exact ⟨‹_›,(Option.some.inj hf).symm⟩
  · contradiction

theorem row (j : b.Time) (x : X) :
    (b.localRun x).steps[j.val]? = some (b.localStep j x) :=
  List.getElem?_eq_getElem _

theorem projection (x : X) :
    (List.ofFn b.localStep).map (fun f => f x) = (b.localRun x).steps := by
  apply List.ext_getElem
  · rw [List.length_map,List.length_ofFn,b.depth x]
  · intro j hj hk
    rw [List.getElem_map,List.getElem_ofFn]; rfl

theorem run [CommRing K] (v : S → K) (x : X) :
    Layer.run b.steps v ∘ p.put x = Layer.run (b.localRun x).steps (v ∘ p.put x) := by
  rw [steps,p.parallel,b.projection]

theorem count (x : X) : (b.localRun x).inner.length = b.first.inner.length := by
  simpa using congrArg List.length (b.timing x)

def testAt (r : b.Test) (x : X) : Band (I x) A :=
  (b.localRun x).inner[r.val]'(Nat.lt_of_lt_of_eq r.isLt (b.count x).symm)

theorem listed (r : b.Test) (x : X) : b.testAt r x ∈ (b.localRun x).inner :=
  List.getElem_mem _

theorem tick (r : b.Test) (x : X) :
    (b.testAt r x).tick = (b.testAt r b.ref).tick := by
  have look (y : X) :
      ((b.localRun y).inner.map Band.tick)[r.val]? = some (b.testAt r y).tick := by
    rw [List.getElem?_map,List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq r.isLt (b.count y).symm)]
    rfl
  exact Option.some.inj ((look x).symm.trans
    ((congrArg (fun l => l[r.val]?) (b.timing x)).trans (look b.ref)))

def test (r : b.Test) : Band S A :=
  { b.testAt r b.ref with grade := p.onRows fun x => (b.testAt r x).grade }

theorem heights (r : b.Test) (x : X) (i : I x) :
    (b.test r).grade (p.put x i) = (b.testAt r x).grade i := by
  change p.onRows (fun x => (b.testAt r x).grade) (p.put x i) = _
  rw [Partition.onRows,p.left]

theorem same_charge (r : b.Test) (x : X) (j : Nat) :
    (b.testAt r x).charge j = (b.test r).charge j :=
  congrArg (fun t => t.charge j) (b.tick r x)

theorem active (r : b.Test) (x : X) (j : Nat) :
    (b.test r).Active j ↔ (b.testAt r x).Active j := by
  have lo := congrArg Tick.lo (b.tick r x)
  have hi := congrArg Tick.hi (b.tick r x)
  change (b.testAt r x).lo = (b.test r).lo at lo
  change (b.testAt r x).hi = (b.test r).hi at hi
  rw [Band.Active,Band.Active,lo,hi]

end Bundle
end ThinMatmul.WindowPower
