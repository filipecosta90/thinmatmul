import StartScale
import StartClear
import StartRibbon

/-! The real-valued program only occurs in the proof. Compile the
rational list with the same row order and common normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6200
set_option cleanup.letToHave false
namespace ThinMatmul.IntegralAlgebra.Initial.Replay
open Population (ell)
open SmoothOrders (needed lengthAt Reserved reservation)
open SingleRun.Spare (reserved)
open SpareCopies Layer IntegralLayers WindowPower GradedMoments
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n d t p H P : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m W)

open RationalStop (real)
open ChainRows (Ribbon)
variable {S T : Type} {C : ℕ} {hm : 0 < m} {s : Schedule S} {v : Schedule T}

open PackedFourier.X (Available)

def packet (t : ℕ) : Program (K R.1) (cells (radius n+1) (rows R t)) ℚ (width n) :=
  eight (radius n) 1 (Decisions.copies (roots R) t) (size R t).size

theorem packet_eq (t : ℕ) :
    List.Forall₂ Same (Layer.blocks fieldBias (radius n) 1 (rows R t) (size R t)) (packet R t) :=
  eight_eq _ _ _ _

theorem clear (t : ℕ) :
    Available (extension R.1).h (m:E m) (radius n) (Program.steps (packet R t)) := by
  rw [← steps_eq (packet_eq R t)]
  exact PackedFourier.X.blocks_clear _ _ _ _ (integral_rows R t)

def timed (t : ℕ) : Program (K R.1) (cells (radius n+1) (rows R t)) ℚ (width n) :=
  packet R t ++ [Wire.block fieldBias (fun i => some (i,(normalizer R).raw^t))]

def one (t : ℕ) : Ribbon R.1 (cells (radius n+1) (rows R t)) (width n) :=
  ⟨integralSteps _ (clear R t) ++
    [PackedFourier.X.factor (radius n) (rows R t) (normalizer R) t],
   PackedFourier.X.bands (timed R t) (Population.ell_pos n)⟩

theorem one_ok (hn : 513 ≤ n) (hu : d ≤ n^5) (fit : t*(n+1) ≤ d*ell n^2) :
    Replays (one R t) (segment R hn hu fit) := by
  constructor
  · simp only [one,segment,execute,PackedFourier.X.normalize,integralSteps_eq,
      steps_eq (packet_eq R t)]
  · have v := joinPairs (packet_eq R t) (.cons (wire
        (fun i => some (i,(normalizer R).raw^t))) .nil)
    exact bands_eq (Population.ell_pos n) v 0

end ThinMatmul.IntegralAlgebra.Initial.Replay
