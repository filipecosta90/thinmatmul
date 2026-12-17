import ThinMatmul.PopulationParameters
import ThinMatmul.MultiRepeat
import ThinMatmul.Extension
import ThinMatmul.BaseChange

/-! An unconditional finite result over the original field. The sizes
and term count are integer functions, including all rounding in the
dyadic construction. This theorem concerns rank. It does not assert a
short list of first forms. -/
namespace ThinMatmul.MultiState
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiTerminal
open ThinMatmul.Copies (Formula XIndex Coordinates)
universe u
variable {K : Type u} [Field K] {n d b k : Nat}

def allForms (r : Rank (copies K d b k)) : Formula K d b k r.terms r.terms where
  extra w i := r.formula.maps.left i (r.wires.get w)
  choose := Sum.inr
  right := right r
  output := output r

theorem allForms_correct (r : Rank (copies K d b k)) : (allForms r).Correct :=
  fun X Y a i j => evaluate r X Y (a,i,j)

open ThinMatmul.Population (start finishDots side width reserved terms ell)

/-- Choose the actual lengths of the two families and the integer
dimensions for every job, including the reserved copy digits. -/
theorem schedule_rank (pts : Available K n (20*ell n)) :
    ∃ R : Rank (copies K (Population.copies n) (side n) (width n)), R.terms = terms n := by
  obtain ⟨p,hp,_⟩ := build_plan pts (start n) (n^8) (Dyadic.level n)
    (I := (finishDots n).copies) (U := side n) (V := width n)
    (Nat.le_refl _) (Nat.le_refl _) (Nat.min_le_left _ _)
  exact ⟨repeatCopies (reserved n) p.solve,(repeat_terms _ p.solve).trans
    (congrArg (reserved n * ·) (p.terms.trans hp))⟩

theorem all_fields (K : Type u) [Field K] (n : Nat) :
    ∃ a : Nat, 0 < a ∧ a ≤ 2*(n+20*ell n+1) ∧
      ∃ F : Formula K (Population.copies n) (side n) (width n)
        (terms n*(a*a)) (terms n*a), F.Correct := by
  obtain ⟨E,fieldE,a,ha,⟨D⟩,pts⟩ := Extension.sufficient K n (20*ell n)
  obtain ⟨R,cost⟩ := schedule_rank pts
  refine ⟨a,D.pos,ha,?_⟩
  rw [← cost]
  exact ⟨(allForms R).descend D,(allForms R).descend_correct D (allForms_correct R)⟩

theorem single_product (K : Type u) [Field K] (n H : Nat) (hp : 0 < H)
    (hs : 0 < side n) (fit : H*H ≤ Population.copies n) :
    ∃ a : Nat, 0 < a ∧ a ≤ 2*(n+20*ell n+1) ∧
      ∃ F : FiniteFormula.Raw K (H*side n) (width n) (terms n*(a*a)) (terms n*a), F.Correct := by
  obtain ⟨a,lo,hi,F,h⟩ := all_fields K n
  exact ⟨a,lo,hi,F.single hp hs fit,F.single_correct hp hs fit h⟩

end ThinMatmul.MultiState
