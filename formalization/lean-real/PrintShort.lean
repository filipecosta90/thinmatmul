import PrintAxes
import StartSegment

/-! A rational certificate for one padded group of digits. -/
namespace ThinMatmul.IntegralAlgebra.ColumnX
open Initial (radius reserve width)
open SpareCopies
open Population (ell)
open SingleRun.Spare (reserved)
open IntegralLayers (exponent raw)
open Layer (Layout Support)
open WindowPower (budget)
open PackedFourier.X (stripe)
open Initial.Replay
open ChainRows (Ribbon)
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
set_option cleanup.letToHave false
section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D N b k : ℕ} {hm : 0 < m} {B S T : Type}

variable (l : List (Axis hm)) (a : Decisions l) (hn : 513 ≤ n) (hu : D ≤ n^5)
    (q : Good n l) (fit : l.length ≤ D*ell n^2)
    (e : B ≃ Fin b) (src dst : Address l B n D ↪ Fin N)
    (enough : b * padded n D * volume l ≤ N)

open Layer GradedMoments

def short (a : Decisions l) (q : Good n l) := eight (radius n) 1 a (support l q).size

theorem short_eq :
    List.Forall₂ Same (Layer.blocks fieldBias (radius n) 1 l (support l q)) (short l a q) :=
  eight_eq _ _ _ _

theorem short_clear :
    PackedFourier.X.Available (extension hm).h (m:E m) (radius n) (Layer.Program.steps (short l a q)) := by
  rw [← steps_eq (short_eq l a q)]
  exact PackedFourier.X.blocks_clear _ _ _ _ (integral l q)

def stageOf (a : Decisions l) (q : Good n l) : Ribbon hm (cells (radius n+1) l) (width n) :=
  ⟨integralSteps _ (short_clear l a q),PackedFourier.X.bands (short l a q) (Population.ell_pos n)⟩

theorem stageOf_ok :
    Replays (stageOf l a q) (segment l hn hu q fit) := by
  constructor
  · simp only [stageOf,segment,Initial.steps,integralSteps_eq,steps_eq (short_eq l a q)]
  · exact bands_eq (Population.ell_pos n) (short_eq l a q) 0

def issue (a : Decisions l) (hn : 513 ≤ n) (q : Good n l) (fit : l.length ≤ D*ell n^2)
    (e : B ≃ Fin b) (src dst : Address l B n D ↪ Fin N)
    (enough : b * padded n D * volume l ≤ N) :=
  enclose (layoutOf l a hn fit enough) (getInput l a hn q fit e src) (getOutput l a hn q fit e dst)
    (duplicate b (duplicate (suffix l n D) (stageOf l a q)))

theorem issue_ok :
    Replays (issue l a hn q fit e src dst enough) (job l hn hu q fit e src dst enough) := by
  rw [issue,layoutOf_eq,getInput_eq,getOutput_eq]
  exact (((stageOf_ok l a hn hu q fit).dup _).dup _).enclose _ _ _ _ _

end
end ThinMatmul.IntegralAlgebra.ColumnX
