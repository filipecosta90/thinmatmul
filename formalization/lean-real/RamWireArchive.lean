import RamWireFrame

/-! Aggregate the bit costs for decoding all grouped listing records
and for output-address probes. The initial vector circuit has no
listing records. Its own construction belongs to the base circuit
generator. -/
namespace ThinMatmul.WordRAM.Flat.Archive
open Straight
variable {a b c d : ℕ}

def physicalSetup : {a b c d : ℕ} → Archive a b c d → ℕ
  | _,_,_,_, .start .. => 0
  | _,_,_,_, .step prev L .. => prev.physicalSetup + L.physicalSetup

def physicalProbe : {a b c d : ℕ} → Archive a b c d → ℕ
  | _,_,_,_, .start .. => 0
  | _,_,_,_, .step prev L .. => max prev.physicalProbe L.physicalProbe

theorem physical_le (v : Archive a b c d) (z : ℕ) (h : Bounded z v) :
    v.physicalSetup ≤ d*(2^46*(z+1)^3) ∧ v.physicalProbe ≤ 2^30*(z+1)^2 := by
  induction v with
  | start => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | step prev L hi hx hk hu hv rows inner ih =>
    rw [Bounded] at h
    obtain ⟨x,y⟩ := L.physical_bound z h.2.2.1
    obtain ⟨a,b⟩ := ih h.2.2.2
    rw [physicalSetup,physicalProbe,Nat.succ_mul]
    exact ⟨Nat.add_le_add a x,max_le b y⟩

theorem physical_bound (s : Script a b c d) :
    (extract s).physicalSetup ≤ d*(2^46*((extract s).size+1)^3) ∧
    (extract s).physicalProbe ≤ 2^30*((extract s).size+1)^2 :=
  physical_le _ _ (bounded s _ le_rfl)

theorem physical_total (s : Script a b c d) :
    let v := extract s
    v.physicalSetup + v.visit.2*v.physicalProbe ≤
      d*(2^46*(v.size+1)^3) + (d+1)*requests d v.size*(2^30*(v.size+1)^2) :=
  Nat.add_le_add (physical_bound s).1 (Nat.mul_le_mul (visit_bound s) (physical_bound s).2)

end ThinMatmul.WordRAM.Flat.Archive
