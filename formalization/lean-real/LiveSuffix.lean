import MoveOrder
import LiveSequence

/-! Split a local window from a block, keeping the whole suffix
in block order. This prevents reordering the passive coordinates
from changing any earlier decision. -/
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

def moves (s n : ℕ) (bands : List ℕ) := BlockVariance.blockMoves s (level n) bands
def before := moves s n t.pre
def inside (_u : Site n d s jobs V) (ls : List ℕ) := moves s n ls
def after := moves s n t.post

theorem ordered_local : (bundle (D u ls) t.ps).Perm (inside u ls) := by
  have eq : bundle (D u ls) t.ps =
      BlockVariance.Reader.moves (Dual.make (IntegralAlgebra.E 1) (level n) ls.reverse
        (show 2 ≤ n by have := u.hn; omega)
        (show 2^level n ≤ n from (Population.mesh_size (by have := u.hn; omega)).2.1) t.ps) := by
    generalize t.ps = xs
    induction xs with
    | nil => rfl
    | cons p xs ih => exact congrArg (fun l => (D u ls).moves ++ l) ih
  rw [eq]
  have h := LiveCap.ordered (IntegralAlgebra.E 1) (level n) ls.reverse
    (show 2 ≤ n by have := u.hn; omega)
    (show 2^level n ≤ n from (Population.mesh_size (by have := u.hn; omega)).2.1) t.ps
  rw [t.length] at h
  exact h.trans (LiveCap.reverse_moves s n ls)

def joint : Insert t.rest t.before (inside u ls) t.after u.word :=
  insert (by simp only [rest,before,after,moves,BlockVariance.blockMoves,List.flatMap_append])
    (by rw [LiveCap.Site.word,t.split]; simp only [before,inside,after,moves,BlockVariance.blockMoves,
      List.flatMap_append])

def localOrder := (Shuffle.make _ _ t.ordered_local).read

def join : Tuple t.rest × t.SmallWord ≃ Tuple u.word :=
  ((Equiv.refl _).prodCongr t.localOrder).trans t.joint.pair

theorem join_score (x : Tuple t.rest) (y : t.SmallWord) :
    BlockVariance.center ℝ u.word (t.join (x,y)) = BlockVariance.center ℝ t.rest x +
      BlockVariance.center ℝ (bundle (D u ls) t.ps) y := by
  exact (t.joint.score x (t.localOrder y)).trans (congrArg (_ + ·)
    ((Shuffle.make _ _ t.ordered_local).score y))

def past (x : Tuple t.rest) := serial t.after (t.joint.out x).2

def start := t.before.length
def stop := t.start + (inside u ls).length

theorem serial_join (x : Tuple t.rest) (y : t.SmallWord) :
    serial u.word (t.join (x,y)) = serial t.before (t.joint.out x).1 ++
      serial (inside u ls) (t.localOrder y) ++ t.past x :=
  t.joint.law x _

theorem tail (x : Tuple t.rest) (y : t.SmallWord) :
    (serial u.word (t.join (x,y))).drop t.start =
      serial (inside u ls) (t.localOrder y) ++ t.past x := by
  rw [t.serial_join,List.append_assoc,start,← serial_size _ (t.joint.out x).1,
    List.drop_left]

theorem later (x : Tuple t.rest) (y : t.SmallWord) :
    (serial u.word (t.join (x,y))).drop t.stop = t.past x := by
  rw [stop,← List.drop_drop,t.tail,← serial_size _ (t.localOrder y),List.drop_left]

theorem unchanged_suffix {x y : Tuple u.word} (same : (t.join.symm x).1 = (t.join.symm y).1) :
    (serial u.word x).drop t.stop = (serial u.word y).drop t.stop := by
  obtain ⟨⟨a,b⟩,rfl⟩ := t.join.surjective x
  obtain ⟨⟨c,d⟩,rfl⟩ := t.join.surjective y
  simp only [Equiv.symm_apply_apply] at same
  rw [t.later,t.later,same]

theorem same_suffix {x y : Tuple u.word}
    (same : (serial u.word x).drop t.start = (serial u.word y).drop t.start) :
    (t.join.symm x).2 = (t.join.symm y).2 ∧
      t.past (t.join.symm x).1 = t.past (t.join.symm y).1 := by
  obtain ⟨⟨a,b⟩,rfl⟩ := t.join.surjective x
  obtain ⟨⟨c,d⟩,rfl⟩ := t.join.surjective y
  rw [t.tail,t.tail] at same
  have h := List.append_inj same (by rw [serial_size,serial_size])
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact ⟨t.localOrder.injective (serial_inj _ h.1),h.2⟩

end
end ThinMatmul.LiveChart.Cut

