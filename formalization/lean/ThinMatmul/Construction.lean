import ThinMatmul.FixedExponent
import ThinMatmul.SeedSizes
import ThinMatmul.FiniteCutsPaths

/-!
The interface used by FixedConstruction for the four-label construction, before expanding
any path or evaluating any tail. All estimates below that stage are
combined in a single conditional theorem. In particular a certificate
does not assume the conclusion of the earlier finite formula lemma or either bound on the
expanded formula.
-/
namespace ThinMatmul.Construction
open Lean.Grind Std ThinMatmul.Copies ThinMatmul.FiniteCuts
open ThinMatmul.WeightedScan (Exponential)
open ThinMatmul.GradedMoments (LocalBounds)
open ThinMatmul.GradedExpansion (Window)
attribute [local instance] Semiring.natCast

universe u v
variable {K : Type u} [CommRing K] {n g R B h : Nat}
  {A : Type v} [CommRing A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
  [OrderedRing A] [DecidableLE A]

def loss (g R n : Nat) := constant g * R * n^8

/-- K is the target, U is the base of the descent and E the evaluation
algebra. A carries the real scores. R is the mesh parameter of Appendix B.
The stage data is required on the first map before the stopping rule. -/
structure Stages (K : Type u) [CommRing K] (A : Type v) [CommRing A] [LE A]
    [DecidableLE A] (n g R B : Nat) where
  U : Type
  E : Type
  S : Type
  [ringU : CommRing U]
  [ringE : CommRing E]
  [eqS : DecidableEq S]
  a : Nat
  d : Nat
  b : Nat
  k : Nat
  r : Nat
  P : Nat
  steps : Nat
  D : Coordinates U E a
  f : Hom U K
  F : Staged E S d b k r 1 P steps
  ws : List (Window F.plan A)
  tests : List (FiniteCuts.Slice A)
  copies : 0 < d
  size : 0 < b
  low : 2^(2*n^9) ≤ d*(b*b)*2^loss g R n
  high : d*(b*b) ≤ 2^(2*(n^9+loss g R n))
  crop : k ≤ b
  width : 2^(n^9) ≤ k^2*2^loss g R n
  products : r ≤ d*(b*b)*2^loss g R n
  degree : a ≤ 2^(g*n^2*R)
  correct : F.Correct
  tracks : F.plan.Tracks ws
  layers : ws.length ≤ g*n*R
  cut : ∀ w ∈ ws, w.width ≤ (n:A)^6
  predecessors : P ≤ 2^(g*n)
  depth : steps ≤ 2^(g*n)
  bits : ∀ s ∈ tests, s.digits.length ≤ B*n^8
  slots : ∀ s ∈ tests, s.rows.length ≤ d*(b*b)*2^(g*n^2*R)
  testCount : tests.length ≤ 2^(g*n^2*R)
  cache : F.cache.length ≤ (tests.map (selected n)).sum

theorem project (s : Stages K A n g R B)
    (E : Exponential A) (localExp : LocalBounds E)
    (scale : A) (norm : scale*((2*B*n^2:Nat):A) = 1)
    (hn : 0 < n) (hB : 0 < B) (hr : 0 < R) (mesh : R ≤ n)
    (many : 4*B*(3*g+2) ≤ n) (square : R*R ≤ 4*n)
    (order : 2 < h) (large : 4*(8*h*constant g)^2 ≤ n) :
    FiniteFormula.ExistsFormula K (2^(n^9+loss g R n)) h := by
  letI := s.ringU
  letI := s.ringE
  letI := s.eqS
  have pc : 0 < constant g := by unfold constant; omega
  obtain ⟨pl,room,gap⟩ := SeedSizes.scale order pc hr square large
  have cg : g ≤ constant g := by unfold constant; grind
  have power : g*n^2*R ≤ loss g R n := by
    rw [loss,Nat.mul_right_comm]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right R cg) (Nat.pow_le_pow_right hn (by decide : 2 ≤ 8))
  have tail := stored_forms E localExp hn hB norm s.tests s.a s.bits s.slots s.testCount
    s.degree mesh many
  have forms : s.F.cache.length*s.a*2^(n^3) ≤ s.d*(s.b*s.b) := by
    unfold extras at tail
    rw [Nat.mul_comm _ s.a]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ s.cache)) tail
  have num : SeedSizes.BatchBounds s.F s.a n (loss g R n) :=
    ⟨s.copies,s.size,s.low,s.high,s.crop,s.width,s.products,
      Nat.le_trans s.degree (Nat.pow_le_pow_right (by decide) power),
      paths _ _ s.tracks hn hr s.layers s.cut s.predecessors s.depth,forms,s.correct⟩
  exact SeedSizes.extract s.F s.D s.f num order pl room gap


/-- The interface between the schedule and extraction. The same n and R must
work over all fields. The constructions themselves may depend on the
field. It suffices to have arbitrarily large scales. -/
def Supply (A : Type v) [CommRing A] [LE A] [DecidableLE A] : Prop :=
  ∃ g B : Nat, 0 < B ∧ ∀ bound : Nat,
    ∃ n R : Nat, bound ≤ n ∧ 0 < R ∧ R ≤ n ∧ R*R ≤ 4*n ∧
    (∃ scale : A, scale*((2*B*n^2:Nat):A) = 1) ∧
    ∀ (K : Type u) [Field K], Nonempty (Stages K A n g R B)

theorem finite_formula (E : Exponential A) (localExp : LocalBounds E)
    (supply : Supply.{u,v} A) : FixedExponent.Lemma31.{u} := by
  intro h order
  obtain ⟨g,B,hB,more⟩ := supply
  obtain ⟨n,R,high,hr,mesh,square,⟨a,norm⟩,stages⟩ :=
    more (1+4*B*(3*g+2)+4*(8*h*constant g)^2)
  have hn : 0 < n := by omega
  have pow : 0 < n^9 := Nat.pow_pos hn
  refine ⟨2^(n^9+loss g R n),Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ n^9+loss g R n by omega),?_⟩
  intro L _
  obtain ⟨s⟩ := stages L
  exact project s E localExp a norm hn hB hr mesh (by omega) square order (by omega)

/-- Combined conditional result. The stage family is required before
the field-independent choices of the constants for each exponent. -/
theorem fixed_exponent {p q : Nat} (E : Exponential A) (localExp : LocalBounds E)
    (supply : Supply.{u,v} A) (beta : 2*p < q) :
    ∃ e W R : Nat, 0 < e ∧
    ∀ (K : Type u) [Field K] (N m : Nat), 0 < N → m^q ≤ N^p →
    ∃ (C : FiniteFormula.Certificate .work K N m FixedExponent.t (4*p)) (r : Nat),
      C.Correct ∧ 0 < r ∧ N ≤ r^e ∧
      C.products*r ≤ N*N*(r + R) ∧ C.work ≤ W*(N*N) :=
  FixedExponent.fixed_exponent (finite_formula E localExp supply) beta

end ThinMatmul.Construction
