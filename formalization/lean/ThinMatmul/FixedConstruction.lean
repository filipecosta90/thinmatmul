import ThinMatmul.MultiSeed
import ThinMatmul.SmallField
import ThinMatmul.MultiTrackHistory
import ThinMatmul.MultiGenerate
import ThinMatmul.LayerSpecialized

/-! The complete discrete four-label construction. Generate both root
families and all batches, implement the first-input map of that very
formula, and descend from a field large enough for its evaluations. -/
namespace ThinMatmul.MultiState
open Lean.Grind Std ThinMatmul.Gains ThinMatmul.Population
open ThinMatmul.WeightedScan (Exponential)
open ThinMatmul.GradedMoments (LocalBounds)
universe u v
variable {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
  [OrderedRing A] {K : Type u} [Field K] {n g : Nat}

/-- No stage data, identities or size estimates are inputs. -/
theorem realize (L : Log A) (hn : 257 ≤ n) (hg : 2001 ≤ g)
    {U : Type} [Field U] (hom : Copies.Hom U K) :
    Nonempty (Realization K n g (r n) 2) := by
  obtain ⟨E,fieldE,a,ha,⟨D⟩,pts⟩ := Extension.sufficient U n (20*ell n)
  obtain ⟨p⟩ := specialized_plan L hn pts
  obtain ⟨code,small,passes,ok⟩ := p.steps.first p.safe p.hd p.hx p.hz p.hk p.pos
  have len := p.count
  have count : code.count ≤ 16*n*r n := by
    rw [Nat.mul_assoc 8] at len
    rw [Nat.mul_assoc 16]
    omega
  obtain ⟨impl⟩ := p.implementation L hn hg code small count ok
  have g0 : 1000 ≤ g := by omega
  have sz := sizes L hn g0 (degree_bound hn g0 ha)
  refine ⟨⟨U,E,a,D,hom,(finishDots n).copies,side n,width n,reserved n,p.plan,?_,impl⟩⟩
  rw [p.cost]
  exact sz

theorem family (L : Log A) : Family.{u} := by
  refine ⟨2001,2,by decide,by decide,?_⟩
  intro bound
  let n := bound+257
  have hn : 257 ≤ n := by omega
  obtain ⟨hr,mesh,sq⟩ := mesh_size hn
  refine ⟨n,r n,by omega,hr,mesh,sq,?_⟩
  intro K _
  obtain ⟨U,fieldU,⟨hom⟩⟩ := SmallField.exists_subfield K
  exact realize L hn (by decide) hom

end ThinMatmul.MultiState
namespace ThinMatmul.FixedConstruction
open Lean.Grind Std ThinMatmul.Gains
open ThinMatmul.WeightedScan (Exponential)
open ThinMatmul.GradedMoments (LocalBounds)
universe u v
variable {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
  [OrderedRing A] [DecidableLE A]

theorem finite_formula (L : Log A) (exp : Exponential A) (bounds : LocalBounds exp) :
    FixedExponent.Lemma31.{u} :=
  MultiState.finite_formula exp bounds (MultiState.family L)

theorem fixed_exponent {p q : Nat} (L : Log A) (exp : Exponential A) (bounds : LocalBounds exp)
    (beta : 2*p < q) :
    ∃ e W R : Nat, 0 < e ∧
    ∀ (K : Type u) [Field K] (N m : Nat), 0 < N → m^q ≤ N^p →
    ∃ (C : FiniteFormula.Certificate .work K N m FixedExponent.t (4*p)) (r : Nat),
      C.Correct ∧ 0 < r ∧ N ≤ r^e ∧
      C.products*r ≤ N*N*(r + R) ∧ C.work ≤ W*(N*N) :=
  FixedExponent.fixed_exponent (finite_formula L exp bounds) beta

end ThinMatmul.FixedConstruction
