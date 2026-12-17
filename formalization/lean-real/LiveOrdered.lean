import LiveSuffix

/-! When executing in reverse time, a window cannot alter the
branch tests of any window still to execute. The grade and all
digit addresses are common to the held histories. -/
namespace ThinMatmul.LiveChart.Cut
open PackedBranch (Job Dots Shapes)
open Population (ell)
open LiveCap (Site)
open ThinMatmul.Dyadic (level Pair)
open ReaderPolicy ReaderPolicy.DyadicBlock
open ReaderResidue (Iso)
open BlockVariance (Tuple)
open IntegralAlgebra
open VectorBranch (On)
open ChainRows.Prefix.Machine
open ChainRows.Prefix.Machine.Live (Instructions applyProgram program)
open RunClock (Counts State)
open scoped Classical
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d s I m : ℕ} {X : Type} {xs : List X}
    {V : Dots} {jobs : List Job} {F : Shapes s}
    {u : Site n d s jobs V} {ls : List ℕ} (t : Cut u F ls)

variable {f : Tuple u.word × Fin (u.passive I F) ≃ On xs}

def canonical (f : Tuple u.word × Fin (u.passive I F) ≃ On xs) : t.Axis f where
  pair := t.join
  score := t.join_score
  chart := asIso (prepare (D u ls) t.ps t.join (t.exact_size I) f)
  label := prepare_label _ _ _ _ _

theorem aligned (f : Tuple u.word × Fin (u.passive I F) ≃ On xs)
    {A : Type} (sched : Schedule A) (p : A ↪ t.Other I × t.Local)
    (q : A ↪ On xs)
    (same : ∀ i, (f.symm (q i)).1 = t.join ((p i).1.1,(box (D u ls) t.ps (p i).2).1)) :
    ∃ a : t.Axis f, a.pair = t.join ∧ ∀ i, a.chart.run (p i) = q i := by
  obtain ⟨e,h,g⟩ := extend (D u ls) t.ps t.join (t.exact_size I) f sched p q same
  exact ⟨⟨t.join,t.join_score,e,h⟩,rfl,g⟩

structure Pass (f : Tuple u.word × Fin (u.passive I F) ≃ On xs) where
  axis : t.Axis f
  eq : axis.pair = t.join
  code : List Entry → Code s

namespace Pass
variable {t : Cut u F ls} (a : t.Pass f) (hI : 0 < I)

def run (m : ℕ) (hI : 0 < I) :=
  (t.segment m a.axis hI (a.code ∘ t.past)).window

theorem earlier (m : ℕ) (hI : 0 < I) (x : (a.run m hI).X)
    (y z : BlockVariance.Reader.Space ((a.run m hI).readers x)) :
    let W := a.run m hI
    let label := fun i => serial u.word (f.symm i).1
    (label (W.part.put x y)).drop t.stop = (label (W.part.put x z)).drop t.stop := by
  apply t.unchanged_suffix
  have h := t.unchanged a.axis hI (a.code ∘ t.past) m x y z
  rw [← a.eq]; exact h

theorem equal_read (m : ℕ) (hI : 0 < I) (x y : On xs)
    (eq : (serial u.word (f.symm x).1).drop t.start =
      (serial u.word (f.symm y).1).drop t.start) :
    Live.read (a.run m hI) x = Live.read (a.run m hI) y := by
  obtain ⟨h₁,h₂⟩ := t.same_suffix eq
  unfold run
  rw [Cut.read,Cut.read,a.eq,check,check,Function.comp_apply,Function.comp_apply,h₁,h₂]

theorem disjoint {ds : List ℕ} {r : Cut u F ds} (m : ℕ) (hI : 0 < I)
    (b : r.Pass f) (ordered : t.stop ≤ r.start) :
    Live.Outside (a.run m hI) (b.run m hI) := by
  intro x y z k h
  refine Eq.trans (b.equal_read m hI _ ((a.run m hI).part.put x y) ?_) h
  have eq := congrArg (List.drop (r.start-t.stop)) (a.earlier m hI x z y)
  simpa only [List.drop_drop,Nat.add_sub_of_le ordered] using eq

end Pass
end
end ThinMatmul.LiveChart.Cut
