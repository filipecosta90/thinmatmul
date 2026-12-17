import LiveLayer

/-! Reassemble a window by successive tensor products at individual
times. On a valid input this equals the exact adaptive reader. -/
namespace ThinMatmul.ReaderPolicy.Setup
open Lean.Grind BlockVariance BlockVariance.Reader SpareCopies
universe u
variable {K : Type u} [CommRing K] {n : Nat} {l : List (Reader K n)}
    {a : Reader K n} (s : Setup l) (q : Word l)
local instance (a : Reader K n) : DecidableEq (Sigma (Window.Point a.shape)) := a.eq

def composite : List Nat → Maps l
  | [] => Maps.one _
  | t::ts => Maps.after (s.atTime q t) (composite ts)

theorem comp_linear (ts : List Nat) : Maps.IsLinear (l:=l) (s.composite q ts) := by
  intro a i
  induction ts with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | cons t ts ih => exact (s.atTime_linear q t i).comp ih

theorem whole (ts : List Nat) :
    Window.compose (ts.map (s.layer q)) = Maps.tensor l (s.composite q ts) := by
  induction ts with
  | nil => exact (Maps.unit l).symm
  | cons t ts ih =>
    rw [List.map_cons,Window.compose,ih]
    exact Maps.compose _ _ (s.atTime_linear q t) (s.comp_linear q ts)

theorem root_time (i : Cursor a l) (ts : List (Fin a.m)) :
    s.composite q (ts.map Fin.val) i =
      Window.Split.original (ts.map fun k => s.select i k q) := by
  induction ts with
  | nil => rfl
  | cons k ts ih =>
    simp only [List.map_cons,composite,Maps.after,Window.Split.original,atTime,dite_eq_left k.isLt,ih]

theorem layers (T : Nat) (same : ∀ {a : Reader K n}, Cursor a l → a.m = T) :
    Window.compose ((List.range T).map (s.layer q)) = Maps.tensor l (s.control.byRoot q) := by
  rw [whole]
  apply congrArg (@Maps.tensor K _ n l)
  funext a i
  have e : (List.finRange a.m).map Fin.val = List.range a.m := by
    apply List.ext_getElem <;> simp
  rw [← same i,← e]
  exact s.root_time q i (List.finRange a.m)

theorem valid_layers (T : Nat) (same : ∀ {a : Reader K n}, Cursor a l → a.m = T)
    (w : PackedHistory.History s.batches) (valid : s.Valid q w)
    (v : Vec K (Space l)) (held : s.Supports w v) :
    Window.compose ((List.range T).map (s.layer q)) v =
      s.control.product s.control.calendar v := by
  rw [layers _ _ T same,s.history_tensor w q valid _ held]

end ThinMatmul.ReaderPolicy.Setup
