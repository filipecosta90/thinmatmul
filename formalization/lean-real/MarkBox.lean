import SeedLabels

/-! The executable Cartesian products keep the original order of physical cells. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ThinMatmul.LiveChart
open BlockVariance ReaderPolicy.Residues ReaderResidue
variable {n m : ℕ}
attribute [local csimp] combine_eq labels_eq insert_eq

def liveBox (D : Digits n m) :
    (ps : List (Shape n)) → Physical D.Labels ps ≃ (Tuple (bundle D ps) × Fin (cells ps))
  | [] => ⟨fun _ => ((),⟨0,by exact Nat.zero_lt_one⟩),fun _ => (),fun _ => rfl,fun _ => by
      apply Prod.ext
      · rfl
      · apply Fin.ext; have : ∀ x : Fin (cells (n:=n) []), x.val = 0 := fun x => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ x.isLt); exact (this _).trans (this _).symm⟩
  | p::ps =>
    ((((labels D).prodCongr (((Equiv.refl (Fin p.v)).prodCongr
      (finProdFinEquiv (m:=p.w) (n:=p.L))).trans finProdFinEquiv)).prodCongr
      (liveBox D ps)).trans (Equiv.prodProdProdComm _ _ _ _)).trans
        ((combine D.moves (bundle D ps)).prodCongr finProdFinEquiv)


theorem box_eq : @box = @liveBox := by
  funext n m D ps
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [box,liveBox,ih]

namespace Cut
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


attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d s I m : ℕ} {X : Type} {xs : List X}
    {V : Dots} {jobs : List Job} {F : Shapes s}
    {u : Site n d s jobs V} {ls : List ℕ} (t : Cut u F ls)

def liveJoint : Insert t.rest t.before (inside u ls) t.after u.word :=
  insert (by simp only [rest,before,after,moves,BlockVariance.blockMoves,List.flatMap_append])
    (by rw [LiveCap.Site.word,t.split]; simp only [before,inside,after,moves,BlockVariance.blockMoves,
      List.flatMap_append])


theorem joint_eq : @joint = @liveJoint := rfl
attribute [local csimp] joint_eq
def liveJoin : Tuple t.rest × t.SmallWord ≃ Tuple u.word :=
  ((Equiv.refl _).prodCongr t.localOrder).trans t.joint.pair
theorem join_eq : @join = @liveJoin := rfl

end Cut
end ThinMatmul.LiveChart
