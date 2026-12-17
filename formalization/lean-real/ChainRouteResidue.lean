import ChainRoutePlan

/-! Every exchange reverses precisely the residual class. Ordinary
reads and skipped digits preserve it. The permutation is independent
of the shared widths and all digit values within a class. -/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind BlockVariance BlockVariance.Reader ReaderResidue
open PackedHistory (History)
universe u
variable {K : Type u} [CommRing K] {N : Nat} {l : List (Reader K N)} {a : Reader K N}

def twists (d : Nat) (x : Nat → Option Bool) : Nat → Relabel d
  | 0 => .same d
  | t+1 => if x t = some true then (twists d x t).thenDo (.reverse d) else twists d x t

theorem child_t {m : Nat} {D : Digits N m} {k : Fin m} (c : Safe D k) (b : Bool) :
    (c.child b).t.val = if b then c.base.d - (c.base.t.val+1) else c.base.t.val := by
  change (if b then (c.base.orient c.other).t.rev else (c.base.orient c.other).t).val = _
  cases b <;> cases c.other <;> rfl

namespace Setup

theorem residue (s : Setup l) (i : Cursor a l) (q : Word l) (w : History s.batches)
    (timed : s.layout = DyadicBlock.clock l) (valid : s.Valid q w)
    (guard : ∀ (k : Fin a.m) (f : Frame Nat), s.source i k q = some f →
      s.Room i k f (s.current i q k.val))
    {d : Nat} (r : Fin d) (size : (a.shape (i.label q)).d = d)
    (start : (a.shape (i.label q)).t.val = r.val) (t : Nat) (le : t ≤ a.m) :
    (s.current i q t).d = d ∧
      (s.current i q t).t.val = ((twists d (choice s.leg s.policy w i.index) t).run r).val := by
  have schedule := s.scheduled i q w valid timed
  induction t with
  | zero => exact ⟨size,start⟩
  | succ t ih =>
    let k : Fin a.m := ⟨t,le⟩
    obtain ⟨len,at_t⟩ := ih (by omega)
    change (s.current i q (k.val+1)).d = _ ∧ (s.current i q (k.val+1)).t.val =
      ((twists d _ (k.val+1)).run r).val
    rw [twists,schedule k,s.advance]
    cases src : s.source i k q with
    | none =>
      have e : s.pick i k q = none := by rw [pick,test,src]; rfl
      rw [e]
      exact ⟨len,at_t⟩
    | some f =>
      have h := s.live i k q f src (guard k f src)
      rw [h]
      let c := s.safe i k f (s.current i q k.val) (guard k f src)
      change (c.child (i.label q k).fst).d = d ∧ (c.child (i.label q k).fst).t.val = _
      refine ⟨(child_d _ _).trans len,?_⟩
      have r₁ : c.base.d = d := len
      have r₂ : c.base.t.val = _ := at_t
      rw [child_t,r₂,r₁]
      cases (i.label q k).fst <;> rfl

end Setup
end ThinMatmul.ReaderPolicy
