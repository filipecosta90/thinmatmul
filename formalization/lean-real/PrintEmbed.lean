import StartRibbon
import ChainResetPort

/-! Embed a checked rational tape in its ambient file. Inverse lookup
uses the finite source schedule. -/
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

open Initial.Replay (place Replays)
open IntegerTape (graded placement)
variable {full : Schedule T} {y : T → ℝ}

def layout [DecidableEq S] (full : Schedule T) (p : T ↪ S) : Layout T S where
  put := p
  get := Ribbon.find full p
  read i := by rw [Ribbon.find_eq]; exact locate_at p i
  inv i j h := by rw [Ribbon.find_eq] at h; exact locate_some p i j h

theorem layout_eq [DecidableEq S] (full : Schedule T) (p : T ↪ S) :
    layout full p = placement p := by
  have h : Ribbon.find full p = locate p := funext (Ribbon.find_eq full p)
  simp only [layout,placement,h]

def rewire [DecidableEq S] (full : Schedule T) (p : T ↪ S) (z : Ribbon hm T P)
    (wide : P ≤ Q) :=
  Initial.Replay.place (layout full p) (⟨z.fs.map (Graded.widenStep wide),z.bs⟩ : Ribbon hm T Q)

theorem rewire_ok [DecidableEq S] (hm : 0 < m) (tape : Tape (E m) P y) (pos : 0 < τ)
    (law : ∀ b ∈ tape.bands τ pos, GradeLaw n D C b full.entries)
    (bits : ∀ f ∈ tape.steps, EdgeBits m B f)
    (wide : P ≤ Q) (nd : full.entries.Nodup) (ns : s.entries.Nodup)
    (p : T ↪ S) (steps : tape.steps.length ≤ u.steps)
    (cap : τ + budget tape.inner ≤ u.grade)
    (z : Ribbon hm T P) (ok : Replays z (graded hm tape pos law)) :
    let code := rewire full p z wide
    code.Rated n D C B s true u ∧ ∀ (v : T → E m) (w : S → K hm),
      w ∘ p = (extension hm).h.map ∘ v → ∀ i,
      Layer.run (raw code.fs) w (p i) = (extension hm).h.map (Layer.run tape.steps v i) := by
  let q := graded hm tape pos law
  have hq : q.Small B := by
    change ∀ f ∈ cleared (tape.steps.map (IntegerTape.factor hm)), EdgeBits m B f
    rwa [IntegerTape.clear]
  let a := (q.widen wide).embed (placement p) s nd ns
  have hc : Replays (rewire full p z wide) a := by
    rw [rewire,layout_eq]
    have w : Replays (⟨z.fs.map (Graded.widenStep wide),z.bs⟩ : Ribbon hm T Q)
        (q.widen wide) := ⟨congrArg (List.map (Graded.widenStep wide)) ok.fs,ok.bs⟩
    exact w.place (placement p) nd ns
  dsimp only
  refine ⟨⟨?_,?_,?_,fun _ => ⟨a,hc.fs.symm,hc.bs,?_⟩⟩,?_⟩
  · rw [hc.fs]
    simpa [a,Graded.embed,Graded.widen,q,graded] using steps
  · rw [hc.fs]
    change exponent (((q.widen wide).fs).map (Graded.embedStep (placement p))) ≤ u.power
    rw [show exponent (((q.widen wide).fs).map (Graded.embedStep (placement p))) =
        exponent (q.widen wide).fs by simp [exponent,Function.comp_def,Graded.embedStep]]
    rw [Graded.widen,Graded.widen_pow]
    exact (IntegerTape.power_zero hm tape.steps).le.trans (Nat.zero_le _)
  · rw [hc.fs]
    exact (hq.widen wide).embed _ _ _ _
  · have eq : budget a.bs = budget (tape.bands τ pos) := by
      simp [a,Graded.embed,Graded.widen,q,graded,budget,Graded.embedBand,Function.comp_def]
    rw [eq,tape.sum]
    exact cap
  · intro v w hw i
    rw [hc.fs]
    refine (congrFun (Graded.read (placement p) (q.widen wide).fs w) i).trans ?_
    change Layer.run (raw (q.fs.map (Graded.widenStep wide))) (w ∘ p) i = _
    rw [Graded.widen_run,hw]
    exact IntegerTape.run_lift hm tape.steps v i

end ThinMatmul.ChainRows.Prefix.Machine.Space
