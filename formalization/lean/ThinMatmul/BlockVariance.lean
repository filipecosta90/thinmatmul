import ThinMatmul.BlockVarianceLabels
import ThinMatmul.PopulationParameters
import ThinMatmul.GradedExpansionCutoff

/-!
# The parameters of the graded sequences in Appendix F

For the actual dyadic mesh, σ = rℓ and 2 ≤ σ ≤ n once n ≥ 513.
The allowed scales are 2ℓ for split blocks, 2 for a window shear
and the ceiling square root of σ for a transform shear. The two
transform size bounds are stated as counts of stages and factors.
-/
namespace ThinMatmul.BlockVariance
open Lean.Grind Std GradedMoments
open ThinMatmul.Population (ell ell_pos ell_lower r)
open ThinMatmul.Dyadic (level)
open ThinMatmul.SpareCopies (Factor)
attribute [local instance] Semiring.natCast
universe u v
variable {n d C P : Nat}

def sigma (n : Nat) := r n * ell n

theorem logarithm (hn : 513 ≤ n) : 4*(ell n)^2 ≤ n := by
  have h (k : Nat) (hk : 9 ≤ k) : 4*(k+1)^2 ≤ 2^k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases e : k = 8
      · subst k; decide
      have z := ih (by omega)
      have a := Nat.mul_le_mul_right (k+1) (show 3 ≤ k+1 by omega)
      rw [show (k+1+1)^2 = (k+1)^2 + 2*(k+1) + 1 by grind,Nat.pow_succ 2 k]
      rw [Nat.pow_two] at z ⊢
      omega
  have p := (Nat.le_log2 (n:=n-1) (by omega)).mpr (show 2^9 ≤ n-1 by omega)
  exact Nat.le_trans (h _ p) (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))

theorem parameters (hn : 513 ≤ n) : 2 ≤ sigma n ∧ (ell n)^2 ≤ sigma n ∧ sigma n ≤ n := by
  have e := logarithm hn
  have a : n ≤ (r n)^2 ∧ (r n)^2 < 4*n := Dyadic.level_bounds (by omega)
  have b : ell n ≤ r n := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  have h : 2 ≤ r n := by
    by_cases h : 2 ≤ r n
    · exact h
    · have t := Nat.pow_le_pow_left (by omega : r n ≤ 1) 2
      omega
  unfold sigma
  refine ⟨Nat.le_trans h (Nat.le_mul_of_pos_right _ (ell_pos n)),?_,?_⟩
  · rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ b
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [Nat.mul_pow]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt a.2))
    rw [Nat.mul_comm 4,Nat.mul_assoc,Nat.pow_two n]
    exact Nat.mul_le_mul_left _ e

variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
  [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]

theorem transform (hn : 513 ≤ n) (hd : 0 < d)
    (bias : Layer.Bias A) (p : Nat) (a : K) (dir : Bool)
    (stages : List (List (Factor K))) (f : List (Factor K))
    (chosen : f ∈ refineParts (d*sigma n) stages)
    (fit : Layer.Support f P) (moves : List Move) :
    let h := height (ell n)
    Distributed (fun i : Location moves h (d*sigma n) f =>
      scale A n (transformTau (sigma n)) * (Layer.shear bias h p a dir f fit).grade i.2.1)
      (gap A n d) (positions bias h p a dir f fit moves (d*sigma n)).entries := by
  have pos : 0 < sigma n := Nat.lt_of_lt_of_le (by decide) (parameters hn).1
  have small := refine_short (Nat.mul_pos hd pos) stages _ chosen
  exact shear bias _ p a dir f fit (by omega) (Nat.succ_pos _) moves _
    (Nat.le_trans small (Nat.mul_le_mul_left _ (transform_cover _)))

/-- Both simultaneous tests on the uniform slots of each actual block,
including any locally selected matrices and all unused reservations. -/
theorem split_window {B R : Nat} (hn : 513 ≤ n) (d : Nat)
    (bands : List Nat) (chosen : bands ∈ splitBlocks n (level n) (sigma n) (ell n))
    (M : Window.Matrices K P (blockMoves d (level n) bands))
    (same : Window.Shape M R B) (few : R ≤ 2*d)
    (bias : Layer.Bias A) (p : Nat) (a : K) (dir : Bool) :
    let h := height (ell n)
    let D := d*sigma n
    R ≤ D ∧
    Distributed (fun i : Window.Slot M h D => scale A n (2*ell n) * center A _ i.1)
      (gap A n d) (Window.all M h D).entries ∧
    Distributed (fun z => scale A n 2 * Window.grade M bias h p a dir D z)
      (gap A n d) (Window.all M h D).entries := by
  have bound : R ≤ d*sigma n := Nat.le_trans few
    (by rw [Nat.mul_comm d]; exact Nat.mul_le_mul_right _ (parameters hn).1)
  have short := refine_short (Nat.pow_pos (n:=2) (ell_pos n)) _ _ chosen
  exact ⟨bound,Window.simultaneous M (by omega) (ell_pos n) short same few _ _ bias p a dir⟩

universe w
variable {I : Type w} {S : Type} {t : Nat}

def parametersList (n d : Nat) (stages : List (List I)) :=
  tests n (level n) (sigma n) (ell n) d stages

theorem sum_bound (hn : 513 ≤ n) (hd : 0 < d)
    (stages : List (List I)) (number : stages.length * sigma n ≤ C*n)
    (factors : stages.flatten.length ≤ C*n*d) :
    (∀ t ∈ parametersList n d stages, 0 < t) ∧
    (parametersList n d stages).sum * ell n ≤ (408+24*C)*n :=
  ⟨positive (ell_pos _) _ _,total (ell_pos _) (parameters hn).2.1 (parameters hn).2.2
    hd _ stages number factors⟩

omit [CommRing K] [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] in
/-- A permutation of the tests does not affect the path-count budget. -/
theorem test_bound [DecidableLE A] {Q : GradedExpansion.Plan K S t P} {γ : A} {J : Type}
    (hn : 513 ≤ n) (hd : 0 < d)
    (stages : List (List I)) (number : stages.length * sigma n ≤ C*n)
    (factors : stages.flatten.length ≤ C*n*d)
    (ts : List (GradedExpansion.Test Q J n γ))
    (order : (ts.map GradedExpansion.Test.τ).Perm (parametersList n d stages)) :
    GradedExpansion.Test.sumTau ts * ell n ≤ (408+24*C)*n := by
  rw [GradedExpansion.Test.sumTau,order.sum_nat]
  exact (sum_bound hn hd stages number factors).2

end ThinMatmul.BlockVariance
