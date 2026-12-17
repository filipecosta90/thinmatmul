import MarkWidths
import ChainRouteObserve
import SeedPolicy

/-! Calculate the chart point from the returned monomial and shared coordinates. -/
set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 900000
attribute [local csimp] ThinMatmul.LiveCap.Computed.route_policy
namespace ThinMatmul
namespace ReaderResidue.Shape
variable {N : Nat}

@[macro_inline] def realizeAt (p : Shape N) {L : Nat} (M : Fin L) (e : p.L = L)
    (valid : label p.positive M.val = p.t) (first : Bool) {w : Bool → Nat}
    (eq : ∀ z, (p.orient (first != z)).v = w z) (u : ∀ z, Fin (w z)) :
    {x : p.Point // x.2.2.val.val = M.val ∧
      ∀ z, coord x (first != z) = (u z).val} := by
  let mono : {i : Fin p.L // label p.positive i.val = p.t} :=
    ⟨Fin.cast e.symm M,valid⟩
  cases first
  · refine ⟨(Fin.cast (eq false).symm (u false),Fin.cast (eq true).symm (u true),mono),rfl,?_⟩
    intro z; cases z <;> rfl
  · refine ⟨(Fin.cast (eq true).symm (u true),Fin.cast (eq false).symm (u false),mono),rfl,?_⟩
    intro z; cases z <;> rfl

end ReaderResidue.Shape

namespace RunClock.Config
attribute [local csimp] eq_landing eq_ports eq_order eq_number eq_starts eq_finishWidths
open BlockVariance BlockVariance.Reader ReaderPolicy ReaderPolicy.Shared
open ReaderPolicy.DyadicBlock ReaderResidue
open PackedHistory (History execute numbers)
universe u
variable {s b B : Nat} {c : Counts} (a : Config)
    (K : Type u) [Lean.Grind.CommRing K] (b₀ r : Nat) (hn : 4 ≤ a.n) (hr : 2^b ≤ a.n)
    (w : State s c) (held : Held) (short : r ≤ Population.ell a.n)
    (v : History (a.batches (itinerary b b₀ r) c))
    (M : Fin s → Fin (2^b₀))
    (u : ∀ z j, Fin (a.finalWidths b₀ r hr w v z j))

def chartChild (q : Word (a.ports K b₀ r hn hr w short v M))
    (ok : (a.landing K b₀ r hn hr w held short v M).Valid q v) :
    let S := a.landing K b₀ r hn hr w held short v M
    {t : S.Returned q // a.Reports K b₀ r hn hr w held short v M u q t ∧
      S.decision (S.land q t) = some (execute S.policy v)} := by
  let S := a.landing K b₀ r hn hr w held short v M
  let point {x} (i : Cursor x (a.ports K b₀ r hn hr w short v M)) :
      let j := a.number K b₀ r hn hr w short v M i
      {p : (S.charts q i).now.Point // p.2.2.val.val = (M j).val ∧
        ∀ z, Shape.coord p (a.order b₀ r w v j != z) = (u z j).val} := by
    let j := a.number K b₀ r hn hr w short v M i
    obtain ⟨L,valid,width⟩ := a.terminal K b₀ r hn hr w held short v M i q ok
    exact Shape.realizeAt _ (M j) L valid (a.order b₀ r w v j) width (fun z => u z j)
  let f : ∀ {x} (i : Cursor x (a.ports K b₀ r hn hr w short v M)),
      (S.charts q i).now.Point := fun i => (point i).val
  refine ⟨Charts.assemble q (S.charts q) f,?_,S.decode_land _ _ v ok⟩
  intro x i
  dsimp only
  rw [Charts.get_assemble]
  exact (point i).property


end RunClock.Config
end ThinMatmul


