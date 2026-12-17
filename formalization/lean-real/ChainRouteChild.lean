import ChainRouteTerminal

/-! Form a terminal tuple from actual returned monomials and
both returned dot indices. All digits of the label word that are
not fixed by the active classes can still be chosen freely. -/
namespace ThinMatmul
namespace ReaderResidue.Shape
variable {N : Nat}

def coord {p : Shape N} (x : p.Point) (b : Bool) : Nat :=
  if b then x.2.1.val else x.1.val

theorem realize (p : Shape N) {L : Nat} (M : Fin L) (e : p.L = L)
    (valid : label p.positive M.val = p.t) (first : Bool) {w : Bool → Nat}
    (eq : ∀ z, (p.orient (first != z)).v = w z) (u : ∀ z, Fin (w z)) :
    ∃ x : p.Point, x.2.2.val.val = M.val ∧
      ∀ z, coord x (first != z) = (u z).val := by
  let mono : {i : Fin p.L // label p.positive i.val = p.t} :=
    ⟨Fin.cast e.symm M,valid⟩
  cases first
  · refine ⟨(Fin.cast (eq false).symm (u false),Fin.cast (eq true).symm (u true),mono),rfl,?_⟩
    intro z; cases z <;> rfl
  · refine ⟨(Fin.cast (eq true).symm (u true),Fin.cast (eq false).symm (u false),mono),rfl,?_⟩
    intro z; cases z <;> rfl

end ReaderResidue.Shape

namespace RunClock.Config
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

def Reports (q : Word (a.ports K b₀ r hn hr w short v M))
    (t : (a.landing K b₀ r hn hr w held short v M).Returned q) : Prop :=
  ∀ {x} (i : Cursor x (a.ports K b₀ r hn hr w short v M)),
    let j := a.number K b₀ r hn hr w short v M i
    let p := Charts.get q ((a.landing K b₀ r hn hr w held short v M).charts q) t i
    p.2.2.val.val = (M j).val ∧
      ∀ z, Shape.coord p (a.order b₀ r w v j != z) = (u z j).val

theorem child (q : Word (a.ports K b₀ r hn hr w short v M))
    (ok : (a.landing K b₀ r hn hr w held short v M).Valid q v) :
    let S := a.landing K b₀ r hn hr w held short v M
    ∃ t : S.Returned q, a.Reports K b₀ r hn hr w held short v M u q t ∧
      S.decision (S.land q t) = some (execute S.policy v) := by
  let S := a.landing K b₀ r hn hr w held short v M
  have point {x} (i : Cursor x (a.ports K b₀ r hn hr w short v M)) :
      let j := a.number K b₀ r hn hr w short v M i
      ∃ p : (S.charts q i).now.Point, p.2.2.val.val = (M j).val ∧
        ∀ z, Shape.coord p (a.order b₀ r w v j != z) = (u z j).val := by
    let j := a.number K b₀ r hn hr w short v M i
    obtain ⟨L,valid,width⟩ := a.terminal K b₀ r hn hr w held short v M i q ok
    exact Shape.realize _ (M j) L valid (a.order b₀ r w v j) width (fun z => u z j)
  let f : ∀ {x} (i : Cursor x (a.ports K b₀ r hn hr w short v M)),
      (S.charts q i).now.Point := fun i => (point i).choose
  refine ⟨Charts.assemble q (S.charts q) f,?_,S.decode_land _ _ v ok⟩
  intro x i
  dsimp only
  rw [Charts.get_assemble]
  exact (point i).choose_spec

theorem physical_child (hb : 4 ≤ B) (p : PackedHistory.Columns)
    (hold : held = ReaderPolicy.decode B (numbers B p v 0)) :
    let S := a.landing K b₀ r hn hr w held short v M
    ∃ h : S.ReturnedHistory, h.history = v ∧
      a.Reports K b₀ r hn hr w held short v M u h.word h.point ∧
      S.decision h.place = some (execute S.policy v) := by
  let S := a.landing K b₀ r hn hr w held short v M
  let q := S.layout.encoded S.policy v
  have good : S.Valid q v := S.valid_encoded hb p v hold
    (a.covers K b₀ r hn hr _ w (a.starts_size b₀ r hn hr w short v M) v)
  obtain ⟨t,report,h⟩ := a.child K b₀ r hn hr w held short v M u q good
  exact ⟨⟨v,q,good,t⟩,rfl,report,h⟩

end RunClock.Config
end ThinMatmul
