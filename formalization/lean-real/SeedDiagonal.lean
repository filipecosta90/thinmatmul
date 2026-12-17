import GapUniversal
import TiltBoundaryRank
import BorderRank

/-! Obtain degree-zero border formulas from the independent
three-level integer circuit proof, with no assumption on field size. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4800
namespace ThinMatmul.Border
open Real Filter Topology Straight Cascade
noncomputable section
universe u
variable {a b c r : ℕ} {K : Type u} [Field K]

def multiplication (K : Type u) [Field K] (a b c : ℕ) : Tensor K where
  L := Grid a b
  M := Grid b c
  R := Grid a c
  val i j k := if i.1 = k.1 ∧ i.2 = j.1 ∧ j.2 = k.2 then 1 else 0

def ExactTerms (r : ℕ) (T : Tensor K) :=
  ∃ (x : T.L → Fin r → K) (y : T.M → Fin r → K) (z : T.R → Fin r → K),
    ∀ i j k, (∑ h, x i h * y j h * z k h) = T.val i j k

theorem exact_terms (h : Decomposition K a b c r) :
    ExactTerms r (multiplication K a b c) := by
  obtain ⟨T,s,_,eq,X,Y,Z,h⟩ := h
  subst r
  refine ⟨fun i t => X i (s.entries.get t),fun j t => Y j (s.entries.get t),
    fun k t => Z k (s.entries.get t),?_⟩
  intro i j k
  have e := h i j k
  have q (F : T → K) :
      (∑ t : Fin s.entries.length, F (s.entries.get t)) = (s.entries.map F).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (F ∘ s.entries.get)).sum = _
    rw [← List.map_ofFn,List.ofFn_get]
  rw [← q] at e
  exact (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans e

theorem ExactTerms.ranked {T : Tensor K} (h : ExactTerms r T) : Ranked r T := by
  obtain ⟨x,y,z,h⟩ := h
  refine Ranked.iff.mpr ⟨fun i j => Polynomial.C (x i j),fun i j => Polynomial.C (y i j),
    fun i j => Polynomial.C (z i j),0,?_⟩
  intro i j k
  simp only [← map_mul,← map_sum,h]
  exact Lead.exact _
end
end ThinMatmul.Border
