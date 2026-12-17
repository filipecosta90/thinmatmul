import ThinMatmul.IntegralListField
import ThinMatmul.OuterSubstitution

/-!
# Sending the terms of one outer formula to the integral short list

This is the substitution in the first step of Appendix I. The inner
identity is given over the integers. It may have more copies than the
number of terms in the outer formula, and neither side has to be square.
-/

namespace ThinMatmul.GroupedCopies
open Lean.Grind MultiTensor OuterBlocks IntegralList FiniteFormula
universe u
variable {K : Type u} [CommRing K] {a b c d x y z r e : Nat}

abbrev Target (d x y z : Nat) := simultaneous Int d x y z
local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Fin d × Grid x y))

theorem entry (f : Copies.Hom Int K)
    (i : Fin d × Grid x y) (j : Fin d × Grid y z) (k : Fin d × Grid x z) :
    f.map ((Target d x y z).coeff i j k) = (simultaneous K d x y z).coeff i j k := by
  simp only [Target,simultaneous,Tensor.prod,diag,matrix,delta,f.mul]
  split <;> split <;> split <;> simp [f.one,f.zero]

theorem rows : (Target d x y z).xs.length = d*(x*y) := by
  change (PackedDigit.cross (List.finRange d) (grid x y).entries).length = _
  rw [PackedDigit.cross_length,List.length_finRange]
  exact congrArg (d * ·) grid_size

variable (F : ListForm K (Target d x y z) r e) (f : Copies.Hom Int K)
def fromList (ok : F.multiple f.map 1) : Rank (simultaneous K d x y z) where
  Wire := Fin r
  eq := inferInstance
  wires := List.finRange r
  distinct := List.nodup_finRange _
  formula :=
    { maps := ⟨fun i w => F.row (F.choose w) i, fun j w => F.right w j, fun k w => F.output w k⟩
      valid := by
        intro i hi j hj k hk
        rw [diag_form _ (List.nodup_finRange _)]
        have h := ok i hi j hj k hk
        rw [Int.one_mul] at h
        refine Eq.trans ?_ (h.trans (entry f i j k))
        apply congrArg (ScanCircuit.sumOn _)
        funext w
        exact CommSemiring.mul_comm _ _ }

theorem available (ok : F.multiple f.map 1) :
    FirstList (fromList F f ok) (d*(x*y)+e) := by
  let all := (Target d x y z).xs.map (Sum.inl (β := Fin e)) ++ (List.finRange e).map Sum.inr
  have len : all.length = d*(x*y)+e := by simp [all,rows]
  refine ⟨fun j => F.row (all.get (j.cast len.symm)),?_⟩
  intro w _
  change Fin r at w
  have mem : F.choose w ∈ all := by
    cases F.choose w with
    | inl t =>
      have h : t ∈ (Target d x y z).xs := mem_pair (List.mem_finRange _) (Schedule.covers _ _)
      simp [all,h]
    | inr t => simp [all]
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp mem
  refine ⟨j.cast len,fun i _ => ?_⟩
  change F.row (F.choose w) i = F.row (all.get j) i
  rw [hj]

theorem apply_outer (G : ListForm Int (Target d x y z) r e) (ok : G.multiple id 1)
    (outer : Rank (matrix K a b c)) (pos : 0 < d) (fit : outer.terms ≤ d) :
    ∃ R : Rank (matrix K (a*x) (b*y) (c*z)), R.terms = r ∧ FirstList R (d*(x*y)+e) := by
  let h := integers K
  have hv := G.cancel h 1 1 (by rw [h.one,Semiring.one_mul]) ok
  obtain ⟨R,hR,L⟩ := combining_copies outer _ pos fit (available _ h hv)
  exact ⟨R,hR.trans (List.length_finRange),L⟩

end ThinMatmul.GroupedCopies
