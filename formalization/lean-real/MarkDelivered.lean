import MarkChild

/-! Returning a concrete chart location in the prescribed residue class. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ThinMatmul.RunClock.Config
attribute [local csimp] eq_landing eq_ports eq_order eq_number eq_starts eq_finishWidths

open BlockVariance BlockVariance.Reader ReaderPolicy ReaderPolicy.Shared
open ReaderPolicy.DyadicBlock ReaderResidue
open PackedHistory (History execute numbers)
variable {s b : Nat} {c : Counts} (a : Config)
    (K : Type) [Lean.Grind.CommRing K] (b₀ r : Nat) (hn : 4 ≤ a.n) (hr : 2^b ≤ a.n)
    (w : State s c) (held : Held) (short : r ≤ Population.ell a.n)
    (v : History (a.batches (itinerary b b₀ r) c))
    (M : Fin s → Fin (2^b₀))
    (u : ∀ z j, Fin (a.finalWidths b₀ r hr w v z j))

def landAt (ds : List Nat) (ps : List (Shape a.n))
    (bands : ds = bandList b₀ r)
    (residues : ps = a.starts b₀ r hn hr w short v M)
    (q : Word (Dual.make K b ds (by omega : 2 ≤ a.n) hr ps))
    (ok : (a.plugged K b₀ r hn hr w held ds ps).Valid q v) :
    let S := a.plugged K b₀ r hn hr w held ds ps
    {y // WindowShear.coordLabels (roots _) y = q ∧ S.Observes v (a.order b₀ r w v)
      (fun j => (M j).val) (fun z j => (u z j).val) y} := by
  subst ds ps
  let S := a.landing K b₀ r hn hr w held short v M
  let pt := a.chartChild K b₀ r hn hr w held short v M u q ok
  let t := pt.val
  refine ⟨S.land q t,S.labels_land q t,⟨v,q,ok,t⟩,rfl,rfl,?_⟩
  intro x i j e
  have eq : a.number K b₀ r hn hr w short v M i = j := Fin.ext e
  subst j
  exact pt.property.1 i

end ThinMatmul.RunClock.Config

