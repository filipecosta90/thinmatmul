import ThinMatmul.PopulationParameters
import ThinMatmul.MultiSafe
import ThinMatmul.LayerInitialPlan

namespace ThinMatmul.MultiState
open Lean.Grind ThinMatmul.Population
universe u
variable {K : Type u} [Field K] {n : Nat}

/-- Slots before restoring the reserved copy coordinates. -/
def capacity (n : Nat) :=
  (start n).copies * (start n).side * (start n).side * (2^n)^(2*n^8)

structure SpecializedPlan (K : Type u) [Field K] (n : Nat) where
  s : Nat
  length : s = 2*n^8
  G : Config s
  H : Config s
  init : G.copies = (start n).copies ∧ G.xy = (start n).side ∧
    G.yz = (start n).width ∧ G.zx = (start n).side
  allX : ∀ i, (G.factors i).output = .x ∧ (G.factors i).x = 2^n
  q : Fin (2^n) → K
  distinct : Function.Injective q
  large : ∀ i, (G.factors i).need ≤ 2^n
  steps : History K G H
  hd : (finishDots n).copies ≤ H.copies
  hx : side n ≤ H.xy
  hz : side n ≤ H.zx
  hk : width n ≤ H.yz
  pos : ∀ i, 0 < (H.factors i).x ∧ 0 < (H.factors i).y ∧ 0 < (H.factors i).z
  safe : steps.Safe (n^8) (2^(6*n)) (capacity n)
  count : steps.count ≤ 8*n*r n

def SpecializedPlan.plan (p : SpecializedPlan K n) :
    Plan K (finishDots n).copies (side n) (width n) :=
  Layer.Initial.plan p.G p.H p.q p.distinct p.large p.steps p.hd p.hx p.hz p.hk p.pos

theorem SpecializedPlan.cost (p : SpecializedPlan K n) :
    p.plan.cost = products (start n) (n^8) n := by
  obtain ⟨i,u,v,w⟩ := p.init
  change p.G.copies * p.G.xy * p.G.yz * p.G.zx * (List.ofFn (fun _ : Fin p.s => 2^n)).prod = _
  rw [← list_of_range,List.map_const',List.length_finRange,List.prod_replicate_nat,i,u,v,w,p.length]
  rfl

end ThinMatmul.MultiState
