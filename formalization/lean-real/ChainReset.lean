import ChainStagePrefix
import RootCompletion
import ThinMatmul.WindowResetResult

/-! Integer-valued window tapes can be placed on a larger register file
and interpreted over the extension ring, without denominator charges.
The placement introduces only zero grades on the unused registers. -/
namespace ThinMatmul.ChainRows.Prefix
open IntegralAlgebra IntegralLayers Layer WindowPower BudgetTransfer
open scoped Classical
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D C P B Q r h τ : ℕ} {hm : 0 < m} {S T : Type} {s : Schedule S}
  {u : Limit} {full : Schedule T} {g : T → ℝ}

namespace IntegerTape

def coefficient (hm : 0 < m) (z : E m) : Coeff (extension hm).h (m:E m) 0 :=
  ⟨(extension hm).h.map z,z,by rw [Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]⟩

def factor (hm : 0 < m) (f : Step (E m) T P) :
    Factor (extension hm).h (m:E m) T P :=
  ⟨0,fun i => coeffs (coefficient hm) (f i)⟩

theorem clear (hm : 0 < m) (fs : List (Step (E m) T P)) :
    cleared (fs.map (factor hm)) = fs := by
  rw [cleared,List.map_map]
  suffices (Factor.cleared ∘ factor hm : Step (E m) T P → _) = id by rw [this,List.map_id]
  funext f i
  simp only [Function.comp_apply,Factor.cleared,factor,coeffs,coefficient,List.map_map,
    Function.comp_def,Prod.mk.eta]
  congr 1
  exact List.map_id _

theorem power_zero (hm : 0 < m) (fs : List (Step (E m) T P)) :
    exponent (fs.map (factor hm)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa using IntegralLayers.bound (fs.map (factor hm)) 0 fun f hf => by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    exact le_rfl

theorem run_lift (hm : 0 < m) (fs : List (Step (E m) T P)) (v : T → E m) (i : T) :
    Layer.run (raw (fs.map (factor hm))) ((extension hm).h.map ∘ v) i =
      (extension hm).h.map (Layer.run fs v i) := by
  have eq := IntegralLayers.execution (fs.map (factor hm)) v i
  rw [clear,power_zero,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul] at eq
  exact eq.symm

def graded (hm : 0 < m) (tape : Tape (E m) P g) (pos : 0 < τ)
    (law : ∀ b ∈ tape.bands τ pos, GradeLaw n D C b full.entries) :
    Graded hm n D C P full where
  fs := tape.steps.map (factor hm)
  bs := tape.bands τ pos
  grade := law
  stop b hb := by simpa only [raw,List.length_map] using tape.last τ pos b hb
  law := by
    constructor
    · intro b hb j f hf hj i
      simp only [raw,List.getElem?_map] at hf
      cases e : tape.steps[j]? with
      | none => simp [e] at hf
      | some f₀ =>
        simp [e] at hf
        subst f
        have L := (tape.valid τ pos).1 b hb j f₀ e hj i
        refine ⟨L.1,?_⟩
        intro a ha
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
        obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
        exact L.2 _ hd
    · intro j hj
      exact (tape.valid τ pos).2 j (by simpa only [raw,List.length_map] using hj)

def placement (p : T ↪ S) : Layout T S :=
  ⟨p,locate p,locate_at p,locate_some p⟩

theorem compile (hm : 0 < m) (tape : Tape (E m) P g) (pos : 0 < τ)
    (law : ∀ b ∈ tape.bands τ pos, GradeLaw n D C b full.entries)
    (bits : ∀ f ∈ tape.steps, EdgeBits m B f)
    (wide : P ≤ Q) (nd : full.entries.Nodup) (ns : s.entries.Nodup)
    (p : T ↪ S) (steps : tape.steps.length ≤ u.steps)
    (cap : τ + budget tape.inner ≤ u.grade) :
    ∃ code : ChainRows.Program hm n D C Q B s true u, ∀ (v : T → E m) (w : S → K hm),
      w ∘ p = (extension hm).h.map ∘ v → ∀ i,
      Layer.run (raw code.fs) w (p i) = (extension hm).h.map (Layer.run tape.steps v i) := by
  let q := graded hm tape pos law
  have hq : q.Small B := by
    change ∀ f ∈ cleared (tape.steps.map (factor hm)), EdgeBits m B f
    rwa [clear]
  let z := (q.widen wide).embed (placement p) s nd ns
  refine ⟨⟨z.fs,?_,?_,(hq.widen wide).embed _ _ _ _,fun _ => ⟨z,rfl,?_⟩⟩,?_⟩
  · simpa [z,Graded.embed,Graded.widen,q,graded] using steps
  · change exponent (((q.widen wide).fs).map (Graded.embedStep (placement p))) ≤ u.power
    rw [show exponent (((q.widen wide).fs).map (Graded.embedStep (placement p))) =
        exponent (q.widen wide).fs by simp [exponent,Function.comp_def,Graded.embedStep]]
    rw [Graded.widen,Graded.widen_pow]
    exact (power_zero hm tape.steps).le.trans (Nat.zero_le _)
  · have eq : budget z.bs = budget (tape.bands τ pos) := by
      simp [z,Graded.embed,Graded.widen,q,graded,budget,Graded.embedBand,Function.comp_def]
    rw [eq,tape.sum]
    exact cap
  · intro v w hw i
    refine (congrFun (Graded.read (placement p) (q.widen wide).fs w) i).trans ?_
    change Layer.run (raw (q.fs.map (Graded.widenStep wide))) (w ∘ p) i = _
    rw [Graded.widen_run,hw]
    exact run_lift hm tape.steps v i

end IntegerTape
end
end ThinMatmul.ChainRows.Prefix
