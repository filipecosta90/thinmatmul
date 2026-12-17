import ThinMatmul.MultiProgram
import ThinMatmul.MultiRepeat

/-! A sufficient input to the fixed-exponent proof. The only circuit
identity required at this point concerns the first map. The other two
maps, the identity of the independent products, all grade distributions
and all cache and path arguments are consequences of the construction. -/
namespace ThinMatmul.MultiState
open Lean.Grind Std ThinMatmul.MultiTerminal ThinMatmul.Layer
open ThinMatmul.Copies (Coordinates Hom)
open ThinMatmul.WeightedScan (Exponential)
open ThinMatmul.GradedMoments (LocalBounds)
universe u v
variable {n g R B : Nat}
  {K : Type u} [CommRing K]
  {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
  [OrderedRing A]

/-- Run the batches without the reserved copies. Apply the resulting
rank formula independently to each of the reserved copy addresses. -/
structure Realization (K : Type u) [CommRing K] (n g R B : Nat) where
  U : Type
  E : Type
  [base : CommRing U]
  [eval : Field E]
  a : Nat
  D : Coordinates U E a
  hom : Hom U K
  d : Nat
  b : Nat
  k : Nat
  reserve : Nat
  plan : Plan E d b k
  sizes : Sizes n g R a (reserve*d) b k (reserve*plan.cost)
  program : Implementation (repeatCopies reserve plan.solve) n g R B

attribute [instance] Realization.base Realization.eval

noncomputable def Realization.stages (f : Realization K n g R B) (hn : 256 ≤ n) (hg : 0 < g)
    (hB : 0 < B) (small : B ≤ n) (hr : 0 < R) (mesh : R ≤ n) :
    Construction.Stages K A n g R B :=
  f.program.compile f.D f.hom (by rw [repeat_terms,Plan.terms]; exact f.sizes)
    hn hg hB small hr mesh

def Family : Prop :=
  ∃ g B : Nat, 0 < g ∧ 0 < B ∧ ∀ bound : Nat,
    ∃ n R : Nat, bound ≤ n ∧ 0 < R ∧ R ≤ n ∧ R*R ≤ 4*n ∧
    ∀ (K : Type u) [Field K], Nonempty (Realization K n g R B)

theorem supply (A : Type v) [Field A] [LE A] [DecidableLE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] (h : Family.{u}) : Construction.Supply.{u,v} A := by
  obtain ⟨g,B,hg,hB,more⟩ := h
  refine ⟨g,B,hB,?_⟩
  intro bound
  obtain ⟨n,R,big,hr,mesh,sq,make⟩ := more (256+B+bound)
  refine ⟨n,R,by omega,hr,mesh,sq,normalize A hB (by omega),?_⟩
  intro K _
  obtain ⟨z⟩ := make K
  exact ⟨z.stages (by omega) hg hB (by omega) hr mesh⟩

theorem finite_formula (exp : Exponential A) (bounds : LocalBounds exp) (h : Family.{u}) :
    FixedExponent.Lemma31.{u} :=
  Construction.finite_formula exp bounds (supply A h)

theorem fixed_exponent {p q : Nat} (exp : Exponential A) (bounds : LocalBounds exp)
    (h : Family.{u}) (beta : 2*p < q) :
    ∃ e W R : Nat, 0 < e ∧
    ∀ (K : Type u) [Field K] (N m : Nat), 0 < N → m^q ≤ N^p →
    ∃ (C : FiniteFormula.Certificate .work K N m FixedExponent.t (4*p)) (r : Nat),
      C.Correct ∧ 0 < r ∧ N ≤ r^e ∧
      C.products*r ≤ N*N*(r + R) ∧ C.work ≤ W*(N*N) :=
  FixedExponent.fixed_exponent (finite_formula exp bounds h) beta

end ThinMatmul.MultiState
