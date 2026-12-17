import SeedMake
import SeedWord
import SeedTrimmed
import LiveResult
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace ThinMatmul.LiveChart
open PackedBranch IntegralAlgebra
open VectorBranch (On Selected)
open ChainRows.Prefix.Machine
open ReaderPolicy WindowPower
open LiveCap (Site)
open PackedHistory (History Batch)
open BlockVariance (Tuple Move center)
open ThinMatmul.Dyadic (level)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d s I : ℕ}
    {V : Dots} {jobs : List Job} {F G : Shapes s}
    {q : Plan s jobs F G} {u : Site n d s jobs V}
    {X A : Type} {ms : List Move} {ls : List ℕ}

def points (f : (Tuple ms × A) ≃ X) (x : X) :=
  center ℚ ms (f.symm x).1

theorem points_real (f : (Tuple ms × A) ≃ X) :
    (fun x => (points f x : ℝ)) = grade f := by
  funext x; exact Space.real_center _ _

theorem score_real {k : ℕ} (a : ReaderResidue.Digits n k) (ps : List (ReaderResidue.Shape n))
    (x : Residues.Physical a.Labels ps) :
    (Residues.grade ℚ a ps x : ℝ) = Residues.grade ℝ a ps x := by
  induction ps with
  | nil => simp [Residues.grade]
  | cons p ps ih =>
    rw [Residues.grade,Residues.grade,Rat.cast_add,ih,
      ReaderResidue.Digits.centered_eq,ReaderResidue.Digits.centered_eq,Space.real_center]

namespace Cut
attribute [local csimp] actions_eq insert_eq
variable (t : Cut u F ls) {f : Layout u I F}
def spliceNow : Insert t.rest t.before (inside u ls) t.after u.word :=
  insert (by simp only [rest,before,after,moves,BlockVariance.blockMoves,List.flatMap_append])
    (by rw [LiveCap.Site.word,t.split]; simp only [before,inside,after,moves,BlockVariance.blockMoves,
      List.flatMap_append])

theorem splice_eq : @joint = @spliceNow := rfl
attribute [local csimp] splice_eq
def behind (x : Tuple t.rest) := serial t.after (t.joint.out x).2
theorem behind_eq : @past = @behind := rfl
attribute [local csimp] behind_eq

def piece (m : ℕ) (a : t.Axis f) (hI : 0 < I) (c : Tuple t.rest → Code s) :
    Residues.Part (E m) n (level n) s (points f) ls.reverse where
  hn := by have := u.hn; omega
  hr := DyadicBlock.radius (by have := u.hn; omega)
  ps := t.ps
  len := t.length
  Z := t.Other I
  z₀ := t.first hI
  zs := outSchedule _ _
  nd := outND _ _
  setup o k := t.make m k (c o.1)
  offset o := center ℚ t.rest o.1
  e := a.chart
  score := by
    intro o i
    apply Rat.cast_injective (α:=ℝ)
    rw [Rat.cast_add,score_real,Space.real_center,points,Space.real_center]
    exact LiveChart.score _ _ a.pair a.score f a.chart a.label o i

variable {t}
def execute (m : ℕ) (hI : 0 < I) (v : t.Pass f) :=
  (t.piece m v.axis hI (v.code ∘ t.past)).window

def entries (m : ℕ) (hI : 0 < I) (o : Order u F) {l : List Batch} (a : Script f l) :=
  o.seq.map fun p j => execute m hI (a p j)

end Cut
end ThinMatmul.LiveChart
