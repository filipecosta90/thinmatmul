import ChainRouteAxis

/-! Exact updates of the two shared dimensions under the replay
orientation. The axis of a skipped split remains in place. -/
namespace ThinMatmul
open ReaderPolicy.Shared ReaderSwap

namespace ReaderResidue.Safe

theorem axis_update {N m : Nat} {D : Digits N m} {k : Fin m} (c : Safe D k)
    (b old new z : Bool) (other : c.other = (old != new)) :
    ((c.child b).orient (new != z)).v =
      if z = new then next (D.second k) b (D.n k)
        (rounded (D.second k) (D.n k) (c.base.orient (old != z)).v)
      else (c.base.orient (old != z)).v := by
  cases old <;> cases new <;> cases z <;>
    simp only [child,Active.child,Choice.active,Shape.trim,other] <;> rfl

end ReaderResidue.Safe

namespace ReaderPolicy.Setup
open Lean.Grind BlockVariance BlockVariance.Reader PackedHistory
universe u
variable {K : Type u} [CommRing K] {N : Nat} {l : List (Reader K N)}
    {a : Reader K N} (s : Setup l)
    (i : Cursor a l) (k : Fin a.m) (q : Word l) (w : History s.batches)

def exchangeBit : Bool := decide (i.index ∈ (execute s.policy w)[k.val]?.getD [])

variable (timed : s.layout = DyadicBlock.clock l)
    (valid : s.Valid q w) (f : Frame Nat) (hit : ideal s.policy w [] k.val = some f)

include timed valid hit

theorem selected_width (read : f.reads s.leg i.index)
    (room : s.oriented.Room i k f (s.oriented.current i q k.val)) :
    let c := s.oriented.safe i k f (s.oriented.current i q k.val) room
    s.oriented.pick i k q = some c ∧
    c.toChoice.activeSize = s.width i q w k.val (axis f.batch) ∧
    s.oriented.current i q (k.val+1) = c.child (s.exchangeBit i k w) := by
  have e : s.oriented.layout.time i k = k.val := by change s.layout.time _ _ = _; rw [timed]; rfl
  have h := s.oriented.exact_pick i k q w valid f (by rw [e]; exact hit) read room
  rw [e] at h
  refine ⟨h.1,?_,h.2⟩
  change ((s.oriented.current i q k.val).orient (Shared.change s.leg s.policy f i.index)).v = _
  rw [change_eq _ _ _ _ _ _ hit]
  rfl

theorem width_read (read : f.reads s.leg i.index)
    (room : s.oriented.Room i k f (s.oriented.current i q k.val)) (z : Bool) :
    s.width i q w (k.val+1) z =
      if z = axis f.batch then next (a.D.second k) (s.exchangeBit i k w) (a.D.n k)
        (rounded (a.D.second k) (a.D.n k) (s.width i q w k.val z))
      else s.width i q w k.val z := by
  let c := s.oriented.safe i k f (s.oriented.current i q k.val) room
  have step := (s.selected_width i k q w timed valid f hit read room).2.2
  have advance : front s.leg i.index s.policy w (k.val+1) = axis f.batch :=
    (remember_succ s.leg i.index s.policy w [] k.val f hit false).trans (ite_eq_left read)
  unfold width
  rw [advance,step]
  exact c.axis_update _ _ _ _ (change_eq _ _ _ _ _ _ hit)

theorem width_skip (idle : ¬ f.reads s.leg i.index) (z : Bool) :
    s.width i q w (k.val+1) z = s.width i q w k.val z := by
  have e : s.oriented.layout.time i k = k.val := by change s.layout.time _ _ = _; rw [timed]; rfl
  have step := s.oriented.exact_skip i k q w valid (by
    intro g h
    rw [e] at h
    cases Option.some.inj (hit.symm.trans h)
    exact idle)
  have advance : front s.leg i.index s.policy w (k.val+1) = front s.leg i.index s.policy w k.val :=
    (remember_succ s.leg i.index s.policy w [] k.val f hit false).trans (ite_eq_right idle)
  unfold width
  rw [advance,step.2]

end ReaderPolicy.Setup
end ThinMatmul
