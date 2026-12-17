import RationalStop
import ThinMatmul.WindowResetRun

/-! The eight local blocks in a window have rational grades.
Compute directly over ℚ, using the number of source letters for each
shear. The split grades use the two integral class widths. -/
set_option autoImplicit false
namespace ThinMatmul.RationalStop
open WindowPower WindowShear Layer GradedMoments BlockVariance.Reader
universe u
variable {K : Type u} [Lean.Grind.CommRing K] {P N : ℕ} {S : Type}

theorem split (m : BlockVariance.Move) (j : m.Slot) :
    m.centered ℝ j = (m.centered ℚ j : ℝ) := by
  simp [BlockVariance.Move.centered,BlockVariance.Move.digit,ReaderSwap.bit]

theorem center (l : List BlockVariance.Move) (i : BlockVariance.Tuple l) :
    BlockVariance.center ℝ l i = (BlockVariance.center ℚ l i : ℝ) := by
  induction l with
  | nil => simp [BlockVariance.center]
  | cons a l ih => rw [BlockVariance.center,BlockVariance.center,ih,split,Rat.cast_add]

omit [Lean.Grind.CommRing K] in
theorem bit (a : Axis K S P) (z : Bool) :
    values (Full.digit (fieldBias : Bias ℝ) a) z =
      (values (Full.digit (fieldBias : Bias ℚ) a) z : ℚ) := by
  cases z <;> simp [values,Full.digit,fieldBias]

theorem shear_eq (h p : ℕ) (dir : Bool) (l : List (Root K P)) :
    (shear (fieldBias : Bias ℝ) h p 1 dir l).grade =
      RationalStop.lift (shear (fieldBias : Bias ℚ) h p 1 dir l).grade := by
  induction l with
  | nil => funext; simp [WindowShear.shear,Full.unit,RationalStop.lift]
  | cons a l ih =>
    funext x
    simp only [WindowShear.shear,Full.product,Full.combined,ih,bit,RationalStop.lift,Rat.cast_add]

def draw {A : Type} : List (ℕ × (S → A)) → List (Band S A)
  | [] => []
  | (width,g)::l => ⟨0,width,2,by decide,g,fun _ => true⟩ :: (draw l).map (shift width)

theorem draw_cast (l : List (ℕ × (S → ℚ))) :
    draw (l.map (fun x => (x.1,RationalStop.lift x.2))) = (draw l).map real := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,draw,draw,ih,List.map_cons,List.map_map,List.map_map]
    rfl

def profile {A : Type} [Lean.Grind.CommRing A] [LE A] (l : Program K S A P) :=
  l.map (fun b => (b.steps.length,b.grade))

omit [Lean.Grind.CommRing K] in
theorem shears {A : Type} [Lean.Grind.CommRing A] [LE A] {g : S → A}
    (l : Program K S A P) (fix : ∀ f ∈ Program.steps l, Fixed g f) :
    (Tape.shears l fix).inner = draw (profile l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [Tape.shears,Tape.join,Tape.shear,ih,profile,List.map_cons,draw]
    rfl

omit [Lean.Grind.CommRing K] in
theorem drawn {A : Type} [Lean.Grind.CommRing A] [LE A] {g : S → A}
    (c : Chunk K S A P g) : (Tape.ofChunk c).inner = draw (profile c.inside) := by
  simp only [Tape.ofChunk,Tape.join,Tape.corrections,List.map_nil,List.append_nil,shears]

variable {l : List (BlockVariance.Reader K N)} (w : Stage l) (h : ℕ) (hn : 2 ≤ N)

theorem stage_profile :
    profile (w.compile (fieldBias : Bias ℝ) h hn).inside =
      (profile (w.compile (fieldBias : Bias ℚ) h hn).inside).map
        (fun x => (x.1,RationalStop.lift x.2)) := by
  simp only [profile,Stage.compile,chunk,widenProgram,Function.comp_def,
    widenBlock_length,varyBlocks,varyRound,List.map_append,List.map_cons,List.map_nil,vary_steps]
  simp only [widenBlock,varyShear,shear_eq,Wire.block]
  simp [Layer.Block.raw]
  all_goals funext; simp [RationalStop.lift]

theorem stage_bands :
    (Tape.ofChunk (w.compile (fieldBias : Bias ℝ) h hn)).inner =
      (Tape.ofChunk (w.compile (fieldBias : Bias ℚ) h hn)).inner.map real := by
  rw [drawn,drawn,stage_profile,draw_cast]

theorem inner (i : Fin 8) :
    w.innerBand (fieldBias : Bias ℝ) h hn i =
      real (w.innerBand (fieldBias : Bias ℚ) h hn i) := by
  have eq := congrArg (fun z => z[i.val]?) (stage_bands w h hn)
  simp only [List.getElem?_map,List.getElem?_eq_getElem
    (by rw [w.inner_length]; exact i.isLt : i.val <
      (Tape.ofChunk (w.compile (fieldBias : Bias ℝ) h hn)).inner.length),
    List.getElem?_eq_getElem (by rw [w.inner_length]; exact i.isLt : i.val <
      (Tape.ofChunk (w.compile (fieldBias : Bias ℚ) h hn)).inner.length),
    Option.map_some,Option.some.injEq] at eq
  exact eq

end ThinMatmul.RationalStop
