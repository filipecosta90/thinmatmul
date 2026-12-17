import ChainRouteBox

/-! A physical address is decoded without any prescribed residue.
Once the local part is known, the shared positions and monomials
are read directly from chart coordinates. -/
namespace ThinMatmul.ReaderPolicy.Setup
open BlockVariance BlockVariance.Reader ReaderResidue
open PackedHistory (History)
variable {K : Type} [Lean.Grind.CommRing K] {N s : ℕ} {l : List (Reader K N)}

def Observes (S : Setup l) (v : History S.batches) (order : Fin s → Bool)
    (M : Fin s → ℕ) (U : Bool → Fin s → ℕ) (y : Space l) : Prop :=
  ∃ h : S.ReturnedHistory, h.place = y ∧ h.history = v ∧
    ∀ {x} (i : Cursor x l) (j : Fin s), i.index = j.val →
      let p := Charts.get h.word (S.charts h.word) h.point i
      p.2.2.val.val = M j ∧ ∀ z, Shape.coord p (order j != z) = U z j

theorem Observes.same {S : Setup l} {v v' : History S.batches}
    {g g' : Fin s → Bool} {M M' : Fin s → ℕ} {U U' : Bool → Fin s → ℕ} {y : Space l}
    (h : S.Observes v g M U y) (h' : S.Observes v' g' M' U' y)
    (len : l.length = s) :
    v = v' ∧ M = M' ∧ (g = g' → U = U') := by
  obtain ⟨p,rfl,rfl,r⟩ := h
  obtain ⟨q,eq,rfl,u⟩ := h'
  obtain rfl := q.injective p eq
  refine ⟨rfl,?_,?_⟩
  · funext j
    obtain ⟨_,i,e⟩ := DyadicBlock.atIndex l j.val (len.symm ▸ j.isLt)
    exact (r i j e).1.symm.trans (u i j e).1
  · intro e; subst g'
    funext z j
    obtain ⟨_,i,e⟩ := DyadicBlock.atIndex l j.val (len.symm ▸ j.isLt)
    exact ((r i j e).2 z).symm.trans ((u i j e).2 z)

theorem Observes.read {S : Setup l} {v : History S.batches} {g : Fin s → Bool}
    {M : Fin s → ℕ} {U : Bool → Fin s → ℕ} {y : Space l}
    (h : S.Observes v g M U y) : S.decision y = some (PackedHistory.execute S.policy v) := by
  obtain ⟨p,rfl,rfl,_⟩ := h
  exact p.readback

end ThinMatmul.ReaderPolicy.Setup

namespace ThinMatmul.RunClock.Config
open BlockVariance BlockVariance.Reader ReaderPolicy ReaderPolicy.Shared
open ReaderPolicy.DyadicBlock ReaderResidue
open PackedHistory (History execute numbers)
variable {s b : Nat} {c : Counts} (a : Config)
    (K : Type) [Lean.Grind.CommRing K] (b₀ r : Nat) (hn : 4 ≤ a.n) (hr : 2^b ≤ a.n)
    (w : State s c) (held : Held) (short : r ≤ Population.ell a.n)
    (v : History (a.batches (itinerary b b₀ r) c))
    (M : Fin s → Fin (2^b₀))
    (u : ∀ z j, Fin (a.finalWidths b₀ r hr w v z j))

/-- Varying the list of bands and shapes by equality allows the clock
to be used directly on an independently indexed partition. -/
noncomputable def plugged (ds : List Nat) (ps : List (Shape a.n)) :
    Setup (Dual.make K b ds (by omega) hr ps) where
  leg := 0
  batches := a.batches (itinerary b b₀ r) c
  policy := PackedLink.natural (a.policy (itinerary b b₀ r) w)
  held := held
  layout := clock _
  shift := shift (itinerary b b₀ r)
  other := Shared.change 0 (PackedLink.natural (a.policy (itinerary b b₀ r) w))
  entry := Dual.make_entry _ _ _ _ _ _

theorem delivered (ds : List Nat) (ps : List (Shape a.n))
    (bands : ds = bandList b₀ r)
    (residues : ps = a.starts b₀ r hn hr w short v M)
    (q : Word (Dual.make K b ds (by omega : 2 ≤ a.n) hr ps))
    (ok : (a.plugged K b₀ r hn hr w held ds ps).Valid q v) :
    let S := a.plugged K b₀ r hn hr w held ds ps
    ∃ y, WindowShear.coordLabels (roots _) y = q ∧ S.Observes v (a.order b₀ r w v)
      (fun j => (M j).val) (fun z j => (u z j).val) y := by
  subst ds ps
  let S := a.landing K b₀ r hn hr w held short v M
  obtain ⟨t,h,_⟩ := a.child K b₀ r hn hr w held short v M u q ok
  refine ⟨S.land q t,S.labels_land q t,⟨v,q,ok,t⟩,rfl,rfl,?_⟩
  intro x i j e
  have eq : a.number K b₀ r hn hr w short v M i = j := Fin.ext e
  subst j
  exact h i

end ThinMatmul.RunClock.Config
