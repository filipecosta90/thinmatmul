import PrintReset
import StartRibbon

/-! Generate the sparse rows and the stopping tests in one common order. -/
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 1100000
set_option cleanup.letToHave false
namespace ThinMatmul.ChainRows.Prefix.Machine.Space
open IntegralAlgebra IntegralLayers WindowPower BudgetTransfer
open ReaderPolicy (WindowData)
open Layer WindowShear BlockVariance.Reader GradedMoments
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D C P B Q r h τ : ℕ} {hm : 0 < m} {A T S X Y : Type}
    {s : Schedule S} {u : Limit} {g : T → ℚ}

open RationalStop (Frame timing real)
open Initial.Replay (Replays)

def packFrame (h : ℕ) (w : WindowData (E m) n r g) :
    Frame (E m) n h (Carrier (h+1) r T) :=
  ⟨w.X,w.ref,w.readers,w.reset.stage,(Partition.padded (h+1) w.reset.axes_count w.part).get⟩

theorem packFrame_eq (h : ℕ) (w : WindowData (E m) n r g) :
    RationalStop.frame h (realWindow w).reset = packFrame h w := rfl

def stamp (hm : 0 < m) (h : ℕ) (hn : 2 ≤ n) (ws : List (WindowData (E m) n r g))
    (pos : 0 < τ) : Ribbon hm (Carrier (h+1) r T) (Machine.width n) :=
  let fs := (Reset.sequence Layer.fieldBias h hn (ws.map WindowData.reset)).steps
  ⟨fs.map (IntegerTape.factor hm),
    (timing hn (ws.map (packFrame h))).close (g ∘ Prod.snd) τ pos⟩

theorem stamp_ok (hm : 0 < m) (h : ℕ) (hn : 2 ≤ n) (ws : List (WindowData (E m) n r g))
    (pos : 0 < τ) {full : Schedule (Carrier (h+1) r T)}
    (law : ∀ b ∈ (Machine.tape h hn (ws.map realWindow)).bands τ pos,
      GradeLaw n D C b full.entries) :
    Replays (stamp hm h hn ws pos)
      (IntegerTape.graded hm (Machine.tape h hn (ws.map realWindow)) pos law) := by
  constructor
  · simp only [stamp,IntegerTape.graded,tape_eq]
  · change (Machine.tape h hn (ws.map realWindow)).bands τ pos = _
    unfold Machine.tape
    refine Eq.trans (RationalStop.sequence_bands h hn ((ws.map realWindow).map WindowData.reset) g rfl τ pos) ?_
    simp only [stamp,List.map_map,Function.comp_def,packFrame_eq]

end ThinMatmul.ChainRows.Prefix.Machine.Space
