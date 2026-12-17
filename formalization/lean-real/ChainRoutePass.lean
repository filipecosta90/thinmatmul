import ChainRouteTarget

/-! Put a physical child into the actual pass, including its outside
coordinates. The pass chart is a bijection onto the full slot set. -/
namespace ThinMatmul.LiveChart.Cut.Pass
open PackedBranch (Job Dots Shapes)
open LiveCap (Site)
open ReaderPolicy
open IntegralAlgebra VectorBranch
open ChainRows.Prefix.Machine
open PackedHistory (execute)
open BlockVariance (Tuple)
open scoped Classical
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d s I : ℕ} {X : Type} {xs : List X}
    {V : Dots} {jobs : List Job} {F : Shapes s}
    {u : Site n d s jobs V} {ls : List ℕ} {t : Cut u F ls}
    {f : Tuple u.word × Fin (u.passive I F) ≃ On xs}
    (a : t.Pass f)

abbrev issued (o : t.Other I) := a.code (t.past o.1)
abbrev Returns := Σ o : t.Other I, t.Child (a.issued o)

def put (m : ℕ) : a.Returns ↪ On xs where
  toFun z := a.axis.chart.run (z.1,t.target (a.issued z.1) m z.2)
  inj' := by
    rintro ⟨o,h⟩ ⟨o',h'⟩ eq
    have e := congrArg a.axis.chart.undo eq
    dsimp only at e
    rw [a.axis.chart.left,a.axis.chart.left] at e
    obtain ⟨rfl,same⟩ := Prod.mk.inj e
    exact congrArg (Sigma.mk o) ((t.target (a.issued o) m).injective same)

theorem put_word (m : ℕ) (z : a.Returns) :
    (f.symm (a.put m z)).1 = t.join (z.1.1,z.2.word) := by
  exact (a.axis.label _ _).trans (by rw [a.eq,t.target_word])

theorem put_at (m : ℕ) (hI : 0 < I) (z : a.Returns) :
    let x := (t.parts m).get (t.target (a.issued z.1) m z.2)
    (a.run m hI).part.put (z.1,x.1) x.2 = a.put m z :=
  congrArg (fun y => a.axis.chart.run (z.1,y)) ((t.parts m).right _)

theorem read_put (m : ℕ) (hI : 0 < I) (z : a.Returns) :
    Live.read (a.run m hI) (a.put m z) =
      some (execute (t.policy (a.issued z.1)) z.2.history) := by
  unfold run
  rw [Cut.read,a.eq,a.put_word,Equiv.symm_apply_apply]
  exact z.2.read

theorem put_valid (m : ℕ) (hI : 0 < I) (z : a.Returns) :
    (a.run m hI).valid (a.put m z) :=
  (Live.live_iff _ _).mpr ⟨_,a.read_put m hI z⟩

end
end ThinMatmul.LiveChart.Cut.Pass
