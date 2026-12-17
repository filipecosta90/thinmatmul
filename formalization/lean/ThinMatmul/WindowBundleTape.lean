import ThinMatmul.WindowBundle
import ThinMatmul.WindowStorage

/-!
# A single tape for all the residue classes

Each time step dispatches by the physical row. The compiler pays
only once for a band, regardless of the number of residue classes.
-/
namespace ThinMatmul.WindowPower.Bundle
open Lean.Grind Layer
universe u v
variable {K : Type u} {A : Type v} [CommRing A] {X S : Type} {I : X → Type} {P : Nat}
    {g : S → A} {p : Partition S I} (b : Bundle K P g p)

theorem law (r : b.Test) : (b.test r).Law b.steps := by
  intro j f hf active
  obtain ⟨h,rfl⟩ := b.at_step _ _ hf
  refine p.all_slots ?_
  intro x i
  have act := (b.active r x j).mp active
  have eq := (b.localRun x).law _ (b.listed r x) _ _ (b.row ⟨j,h⟩ x) act i
  rw [Partition.step_at,Row.map]
  constructor
  · exact (b.heights r x _).trans (eq.1.trans (b.heights r x i).symm)
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    dsimp only
    rw [b.heights,b.heights,eq.2 u hu,b.same_charge]

theorem outer (j : Nat) (f : Step K S P) (hf : b.steps[j]? = some f) :
    ∀ s, g (f s).main.1 = g s ∧ ∀ a ∈ (f s).extra,
      g a.1 = g s + (if b.first.pay j then 1 else 0) := by
  obtain ⟨h,rfl⟩ := b.at_step _ _ hf
  refine p.all_slots ?_
  intro x i
  have eq := (b.localRun x).outer _ _ (b.row ⟨j,h⟩ x) i
  rw [b.charge] at eq
  rw [Partition.step_at,Row.map,b.agrees]
  constructor
  · exact (congrArg (· + b.offset x) eq.1).trans (b.agrees x i).symm
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    dsimp only
    rw [b.agrees,b.agrees,eq.2 u hu]
    grind

theorem at_ref (r : b.Test) : b.testAt r b.ref = b.first.inner.get r := rfl

def tape : Tape K P g where
  steps := b.steps
  inner := List.ofFn b.test
  pay := b.first.pay
  law := by
    intro a ha
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp ha
    exact b.law _
  ends := by
    intro a ha
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp ha
    rw [b.length]
    exact b.first.ends _ (b.listed r b.ref)
  outer := b.outer
  covered := by
    intro j hj skip
    rw [b.length] at hj
    obtain ⟨a,ha,act,pay⟩ := b.first.covered j hj skip
    obtain ⟨r,rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨b.test r,List.mem_ofFn.mpr ⟨r,rfl⟩,act,pay⟩

theorem ticks :
    b.tape.inner.map Band.tick = b.first.inner.map Band.tick := by
  change (List.ofFn b.test).map Band.tick = _
  apply List.ext_getElem
  · simp
  · intro j hj hk
    rw [List.getElem_map,List.getElem_ofFn,List.getElem_map]; rfl

theorem cost : budget b.tape.inner = budget b.first.inner := by
  have h := congrArg (List.map Tick.τ) b.ticks
  rw [List.map_map,List.map_map] at h
  exact congrArg List.sum h

theorem visits_eq : visits b.tape.inner = visits b.first.inner := by
  have h := congrArg (List.map fun t : Tick => t.hi+1-t.lo) b.ticks
  rw [List.map_map,List.map_map] at h
  exact congrArg List.sum h

end ThinMatmul.WindowPower.Bundle
