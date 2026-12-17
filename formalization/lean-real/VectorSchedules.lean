import VectorPath

/-! Schedules may be empty after the expansion into individual paths.
The generated list preserves the exact input and output orders. -/
set_option autoImplicit false
namespace ThinMatmul.RawPort
open Transpose

universe w
variable {K : Type w} {I O : Type} {M t : ℕ} {a : Schedule I}

structure Generated (a : Schedule I) (t : ℕ) where
  out : List I
  cost : ℕ
  ok : out = a.entries
  paid : cost ≤ (a.size+1)*t

def Generated.widen (g : Generated a t) (h : t ≤ M) : Generated a M :=
  ⟨g.out,g.cost,g.ok,g.paid.trans (Nat.mul_le_mul_left _ h)⟩

def Vector.Written.generate (w : Vector.Written a t) : Generated a t :=
  ⟨w.out,w.cost,w.ok,w.paid⟩

def Generated.ord (r : ℕ) : Generated (Schedule.fin r) (vectorLimit M) :=
  ⟨List.finRange r,(r+1)*8,rfl,by
    rw [Schedule.size_fin]
    exact Nat.mul_le_mul_left _ (by unfold vectorLimit;omega)⟩

structure Lists (P : Network K I O) (t : ℕ) where
  inputs : Generated P.inputs t
  outputs : Generated P.outputs t

def Lists.widen {P : Network K I O} (r : Lists P t) (le : t ≤ M) : Lists P M :=
  ⟨r.inputs.widen le,r.outputs.widen le⟩

theorem preFee_le_limit (h : t ≤ M) : preFee M t ≤ vectorLimit M := by
  have le : preFee M t ≤ preFee M M := by unfold preFee Vector.powerCost;gcongr
  unfold vectorLimit
  omega

end ThinMatmul.RawPort
