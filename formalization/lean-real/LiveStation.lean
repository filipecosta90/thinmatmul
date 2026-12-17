import LiveLift

/-! In a fixed history use its recovered list of exchanges on every
occupied part. Unoccupied parts can take an arbitrary rank word. -/
namespace ThinMatmul.LiveChart
open IntegralAlgebra
open ReaderPolicy
open SpareCopies (Linear Op Vec plus scale)
open ChainRows.Prefix.Machine
open BlockVariance (Reader)
open BlockVariance.Reader (roots Space Cursor)
open PackedHistory (History execute)
open BlockVariance.Reader (Maps)
open scoped Classical
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n r : ℕ} {X : Type} {g : X → ℝ} (hm : 0 < m)
  (W : WindowData (E m) n r g) (v : Payload)

def playback {l : List (Reader (E m) n)} (s : Setup l) (v : Payload) :
    History s.batches :=
  if h : ∃ w, execute s.policy w = v then h.choose else firstRanks _

theorem playback_at {l : List (Reader (E m) n)} (s : Setup l) (w : History s.batches) :
    playback s (execute s.policy w) = w := by
  have h : ∃ t, execute s.policy t = execute s.policy w := ⟨w,rfl⟩
  rw [playback,dite_eq_left h]
  exact PackedHistory.execute_injective _ h.choose_spec

def localOp (t : ℕ) (x : W.X) :=
  let s := W.setup x
  s.layer (s.canonical (playback s v)) t

def simultaneous (t : ℕ) := W.part.assemble (localOp W v t)

theorem simultaneous_linear (t : ℕ) : Linear (simultaneous W v t) := by
  have h (x : W.X) : Linear (localOp W v t x) := Setup.layer_linear ..
  constructor
  · intro a b
    funext i
    let x := (W.part.get i).1
    exact congrFun ((h x).add (a ∘ W.part.put x) (b ∘ W.part.put x)) (W.part.get i).2
  · intro c a
    funext i
    let x := (W.part.get i).1
    exact congrFun ((h x).mul c (a ∘ W.part.put x)) (W.part.get i).2

theorem one_part (ts : List ℕ) (a : Vec (E m) X) (x : W.X) :
    Window.compose (ts.map (simultaneous W v)) a ∘ W.part.put x =
      Window.compose (ts.map (fun t => localOp W v t x)) (a ∘ W.part.put x) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons,List.map_cons,Window.compose,Window.compose,Function.comp_apply,
      Function.comp_apply,simultaneous,W.part.restrict,ih]

def Aligned (a : Vec (E m) X) : Prop :=
  ∀ x z, a (W.part.put x z) ≠ 0 →
    Live.lookup (W.setup x) (WindowShear.coordLabels (roots _) z) = some v

def Uniform (T : ℕ) : Prop :=
  ∀ (x : W.X) {b : Reader (E m) n}, Cursor b (W.readers x) → b.m = T

theorem in_part {T : ℕ} (len : Uniform W T) (a : Vec (E m) X)
    (ok : Aligned W v a) (x : W.X) :
    Window.compose ((List.range T).map (simultaneous W v)) a ∘ W.part.put x =
      W.reset.action a ∘ W.part.put x := by
  rw [one_part,W.restrict]
  let s := W.setup x
  let w := playback s v
  let q := s.canonical w
  let b := a ∘ W.part.put x
  have support : s.Supports w b := by
    intro z nz
    have h := ok x z nz
    unfold Live.lookup at h
    obtain ⟨t,yes,eq⟩ := (recover_iff ..).mp h
    have e : w = t := by
      unfold w
      rw [show v = execute s.policy t from by first | exact eq | exact eq.symm, playback_at]
    rw [e]
    exact yes
  change Window.compose ((List.range T).map (s.layer q)) b =
    s.control.product s.control.calendar b
  by_cases ht : ∃ z, b z ≠ 0
  · obtain ⟨z,nz⟩ := ht
    exact s.valid_layers q T (len x) w (s.canonical_valid w _ (support z nz)) b support
  have zero : b = fun _ => 0 := funext fun z => by
    exact Classical.byContradiction fun ne => ht ⟨z,ne⟩
  rw [zero,s.layers _ T (len x),(Maps.tensor_linear _ (s.byRoot_linear q)).zero,
    (s.control.product_linear _).zero]

theorem reset_eq {T : ℕ} (len : Uniform W T) (a : Vec (E m) X)
    (ok : Aligned W v a) :
    Window.compose ((List.range T).map (simultaneous W v)) a = W.reset.action a := by
  funext i
  exact (W.part.right i) ▸ congrFun (in_part W v len a ok (W.part.get i).1) (W.part.get i).2

def operator (s : Schedule X) (t : ℕ) := liftOp hm s (simultaneous W v t)

theorem operator_linear (s : Schedule X) (t : ℕ) : Linear (operator hm W v s t) :=
  linear_lift ..

theorem compiled (s : Schedule X) {T : ℕ} (len : Uniform W T) (a : Vec (E m) X)
    (ok : Aligned W v a) :
    Window.compose ((List.range T).map (operator hm W v s)) (scalar hm a) =
      scalar hm (W.reset.action a) := by
  rw [← reset_eq W v len a ok,← lift_word hm s _ (fun U h => by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    exact simultaneous_linear W v t), List.map_map]
  rfl

end
end ThinMatmul.LiveChart
