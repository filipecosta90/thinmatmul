import ChainRouteWindow

/-! One physical operator per job. All roots of the dyadic window
move on the same clock, including those taking identity steps. -/
namespace ThinMatmul.ReaderPolicy.Setup
open Lean.Grind BlockVariance BlockVariance.Reader SpareCopies
universe u
variable {K : Type u} [CommRing K] {n : Nat} {l : List (Reader K n)}
    {a : Reader K n} (s : Setup l) (q : Word l)

section
local instance (a : Reader K n) : DecidableEq (Sigma (Window.Point a.shape)) := a.eq

def atTime (t : Nat) : Maps l := fun {a} i =>
  if h : t < a.m then (s.select i ⟨t,h⟩ q).map else id

theorem atTime_linear (t : Nat) : Maps.IsLinear (l:=l) (s.atTime q t) := by
  intro a i
  simp only [atTime]
  split
  · exact (s.select i ⟨t,by assumption⟩ q).linear
  exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩

def layer (t : Nat) : Op K (Space l) := Maps.tensor l (s.atTime q t)

theorem layer_linear (t : Nat) : Linear (s.layer q t) :=
  Maps.tensor_linear _ (s.atTime_linear q t)

theorem layer_entry [DecidableEq (Space l)] (t : Nat) (x y : Space l) :
    s.layer q t (Layer.delta x) y =
      (List.ofFn fun j : Fin l.length =>
        let i := Cursor.fromFin l j
        s.atTime q t i (Layer.delta (i.read x)) (i.read y)).prod :=
  Maps.entry _ _ (s.atTime_linear q t) x y

end

theorem atTime_entry (i : Cursor a l) (k : Fin a.m) (x y : Local a) :
    s.atTime q k.val i (Layer.delta x) y =
      ((s.rounds i k q).split K).map (Layer.delta x) y := by
  unfold atTime
  rw [dite_eq_left k.isLt]
  rfl

end ThinMatmul.ReaderPolicy.Setup
